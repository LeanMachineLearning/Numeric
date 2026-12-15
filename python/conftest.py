"""Hypothesis profiles: `default` (60 examples per test), `ci` (200) and `thorough` (1000), chosen by
the environment variable `HYPOTHESIS_PROFILE`."""

import os

from hypothesis import HealthCheck, settings

for name, n in [("default", 60), ("ci", 200), ("thorough", 1000)]:
    settings.register_profile(
        name, max_examples=n, deadline=None, suppress_health_check=[HealthCheck.too_slow]
    )
settings.load_profile(os.environ.get("HYPOTHESIS_PROFILE", "default"))
