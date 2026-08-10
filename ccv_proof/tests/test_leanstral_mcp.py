from __future__ import annotations

import asyncio
import importlib.util
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock


PROJECT_ROOT = Path(__file__).resolve().parents[1]
MODULE_PATH = PROJECT_ROOT / "scripts" / "leanstral_mcp.py"


def load_harness():
    spec = importlib.util.spec_from_file_location("leanstral_mcp", MODULE_PATH)
    if spec is None or spec.loader is None:
        raise RuntimeError("could not load Leanstral harness")
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


harness = load_harness()


class RecordingContext:
    def __init__(self) -> None:
        self.updates: list[tuple[float, float | None, str | None]] = []

    async def report_progress(
        self, progress: float, total: float | None = None,
        message: str | None = None,
    ) -> None:
        self.updates.append((progress, total, message))


class BlockingContext:
    async def report_progress(
        self, progress: float, total: float | None = None,
        message: str | None = None,
    ) -> None:
        del progress, total, message
        await asyncio.Event().wait()


class HarnessUnitTests(unittest.TestCase):
    def test_vibe_command_finds_persistent_uv_tool_outside_path(self) -> None:
        expected = Path.home() / ".local" / "bin" / "vibe"
        self.assertTrue(expected.is_file())
        with (
            mock.patch.dict(
                os.environ, {"PATH": "/usr/bin"}, clear=False
            ),
            mock.patch.object(harness.shutil, "which", return_value=None),
        ):
            self.assertEqual(harness._vibe_command(), [str(expected)])

    def test_unattended_prompt_forbids_confirmation_pause(self) -> None:
        prompt = harness._build_attempt_prompt("Prove foo.", 1, 1, [])
        self.assertIn("unattended programmatic invocation", prompt)
        self.assertIn("Do not pause", prompt)

    def test_stream_message_extracts_current_vibe_assistant_content(self) -> None:
        line = (
            '{"id":"msg-1","type":"message","role":"assistant",'
            '"generationStatus":"completed","content":['
            '{"type":"text","text":"done\\nLEANSTRAL_STATUS: success"}]}'
        )
        parsed = harness._parse_stream_message(line)
        self.assertEqual(parsed.role, "assistant")
        self.assertEqual(parsed.content, "done\nLEANSTRAL_STATUS: success")
        self.assertEqual(parsed.activity, "Leanstral returned an assistant turn.")

    def test_stream_message_labels_current_vibe_effect_without_output(self) -> None:
        line = (
            '{"id":"effect-1","type":"effect","title":"bash",'
            '"generationStatus":"completed","detail":{},'
            '"state":{"status":"completed","outputText":"private output"}}'
        )
        parsed = harness._parse_stream_message(line)
        self.assertEqual(parsed.activity, "Leanstral tool completed: bash.")
        self.assertEqual(parsed.content, "")

    def test_redaction_removes_key_from_diagnostics(self) -> None:
        with mock.patch.dict(os.environ, {"MISTRAL_API_KEY": "secret-value"}):
            result = harness._redact_secrets(
                "MISTRAL_API_KEY=secret-value and secret-value"
            )
        self.assertNotIn("secret-value", result)
        self.assertEqual(result.count("[REDACTED]"), 2)

    def test_verification_only_runs_for_reported_success(self) -> None:
        self.assertTrue(harness._should_verify("success", True))
        self.assertFalse(harness._should_verify("retry", True))
        self.assertFalse(harness._should_verify("unreported", True))
        self.assertFalse(harness._should_verify("success", False))

    def test_child_environment_uses_project_writable_cache(self) -> None:
        with mock.patch.dict(
            os.environ,
            {"UV_CACHE_DIR": "/read-only/home/cache"},
            clear=False,
        ):
            result = harness._child_environment()
        self.assertEqual(
            result["UV_CACHE_DIR"],
            str(PROJECT_ROOT / ".leanstral-cache" / "uv"),
        )
        self.assertEqual(result["UV_NO_PROGRESS"], "1")

    def test_installed_lean_agent_is_actual_leanstral_1_5(self) -> None:
        self.assertEqual(
            harness._installed_lean_agent_model(),
            ("leanstral", "labs-leanstral-1-5"),
        )

    def test_mcp_schema_injects_context_instead_of_exposing_it(self) -> None:
        tool = harness.mcp._tool_manager.get_tool("ask_leanstral")
        self.assertNotIn("ctx", tool.parameters["properties"])
        self.assertEqual(tool.parameters["required"], ["task"])


class HarnessProcessTests(unittest.IsolatedAsyncioTestCase):
    async def test_blocked_progress_consumer_cannot_wedge_attempt(self) -> None:
        fake_vibe = PROJECT_ROOT / "tests" / "fixtures" / "fake_vibe.py"
        with (
            mock.patch.object(
                harness, "_vibe_command", return_value=[sys.executable, str(fake_vibe)]
            ),
            mock.patch.object(harness, "PROGRESS_REPORT_TIMEOUT_SECONDS", 0.01),
        ):
            response = await asyncio.wait_for(
                harness._run_vibe_attempt(
                    "test prompt", 3, 5000, 10, BlockingContext()
                ),
                timeout=1,
            )
        self.assertIn("LEANSTRAL_STATUS: success", response)

    async def test_busy_run_lock_returns_bounded_error(self) -> None:
        await harness._run_lock.acquire()
        try:
            with (
                mock.patch.object(
                    harness, "RUN_LOCK_ACQUISITION_TIMEOUT_SECONDS", 0.01
                ),
                mock.patch.dict(os.environ, {"MISTRAL_API_KEY": "test-key"}),
            ):
                with self.assertRaisesRegex(RuntimeError, "busy"):
                    await harness.ask_leanstral(
                        "Analyze a theorem.",
                        RecordingContext(),
                        max_tokens=1000,
                        timeout_seconds=60,
                        verify_with_lake=False,
                    )
        finally:
            harness._run_lock.release()

    async def test_streaming_attempt_reports_progress_and_returns_last_response(self) -> None:
        fake_vibe = PROJECT_ROOT / "tests" / "fixtures" / "fake_vibe.py"
        context = RecordingContext()
        with mock.patch.object(
            harness, "_vibe_command", return_value=[sys.executable, str(fake_vibe)]
        ):
            response = await harness._run_vibe_attempt(
                "test prompt", 3, 5000, 10, context
            )
        self.assertIn("LEANSTRAL_STATUS: success", response)
        self.assertGreaterEqual(len(context.updates), 3)
        progress = [item[0] for item in context.updates]
        self.assertEqual(progress, sorted(set(progress)))

    async def test_timeout_terminates_process_group(self) -> None:
        sleeper = PROJECT_ROOT / "tests" / "fixtures" / "sleeping_vibe.py"
        context = RecordingContext()
        with tempfile.TemporaryDirectory() as temp_dir:
            pid_file = Path(temp_dir) / "pid"
            with (
                mock.patch.object(
                    harness,
                    "_vibe_command",
                    return_value=[sys.executable, str(sleeper)],
                ),
                mock.patch.dict(
                    os.environ, {"LEANSTRAL_TEST_PID_FILE": str(pid_file)}
                ),
            ):
                with self.assertRaisesRegex(RuntimeError, "exceeded") as caught:
                    await harness._run_vibe_attempt(
                        "test prompt", 3, 5000, 1, context
                    )
            self.assertIn("Last activity:", str(caught.exception))
            pid = int(pid_file.read_text(encoding="utf-8"))
            await asyncio.sleep(0.05)
            with self.assertRaises(ProcessLookupError):
                os.kill(pid, 0)


if __name__ == "__main__":
    unittest.main()
