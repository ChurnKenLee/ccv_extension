from __future__ import annotations

import json
import sys


messages = [
    {
        "id": "assistant-1",
        "type": "message",
        "role": "assistant",
        "generationStatus": "completed",
        "content": [{"type": "text", "text": "I will inspect the theorem."}],
    },
    {
        "id": "effect-1",
        "type": "effect",
        "title": "read_file",
        "generationStatus": "completed",
        "detail": {},
        "state": {"status": "completed", "outputText": "x" * 100_000},
    },
    {
        "id": "assistant-2",
        "type": "message",
        "role": "assistant",
        "generationStatus": "completed",
        "content": [
            {
                "type": "text",
                "text": (
                    "Proof completed.\n"
                    "LEANSTRAL_STATUS: success\n"
                    "LEANSTRAL_APPROACH: fixture"
                ),
            }
        ],
    },
]
for message in messages:
    print(json.dumps(message), flush=True)
print("diagnostic from fake Vibe", file=sys.stderr, flush=True)
