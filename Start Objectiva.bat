@echo off
rem Double-click this file to open The Objectiva in your browser.
cd /d "%~dp0"
where py >nul 2>nul
if %errorlevel%==0 (
    py -m objectiva web
) else (
    python -m objectiva web
)
if errorlevel 1 pause
