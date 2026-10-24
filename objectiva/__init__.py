"""Execution engine for The Exonegalysis, the formal core of Lexomorphia Objectiva."""

from .certify import Certificate, certify
from .dynamics import Params, classify, contradiction_entropy, equilibria, lambda_c, simulate

__all__ = ["Certificate", "Params", "certify", "classify", "contradiction_entropy", "equilibria", "lambda_c", "simulate"]
