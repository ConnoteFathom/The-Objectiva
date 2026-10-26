@echo off
rem Double-click this file to open The Objectiva in its own window.
rem The first time, it also puts a "The Objectiva" shortcut on the desktop and in the Start menu.
cd /d "%~dp0"
where py >nul 2>nul
if %errorlevel%==0 (
    py -m objectiva app
) else (
    python -m objectiva app
)
if errorlevel 1 pause
