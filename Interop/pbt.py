"""Seeded comparisons of sequences. No protocol or process dependencies."""

import os
import random
import subprocess


def check(label, count, generate, observe, minimum=0):
    """On disagreement, delete one element at a time and compare again."""
    seed = int(os.environ.get("WEBLIB_SEED", "20261221"))
    rng = random.Random(seed)

    def difference(value):
        try:
            left, right = observe(value)
            if left != right:
                return f"{left!r} != {right!r}"
        except (ValueError, subprocess.SubprocessError) as exc:
            return repr(exc)
        return None

    for _ in range(count):
        sample = generate(rng)
        failure = difference(sample)
        if failure is None:
            continue
        i = 0
        while len(sample) > minimum and i < len(sample):
            smaller = sample[:i] + sample[i + 1:]
            result = difference(smaller)
            if result is None:
                i += 1
            else:
                sample, failure, i = smaller, result, 0
        raise AssertionError(f"{label}, WEBLIB_SEED={seed}, reduced input={sample!r}, {failure}")
    print(f"| {label} | {count} matched | generated · seed {seed} |")
