# Whcm_monitor — 琴房监控 Piano Room Monitor

[![Latest Release](https://img.shields.io/github/v/release/1235840/Whcm_monitor)](https://github.com/1235840/Whcm_monitor/releases/latest)
![Platform](https://img.shields.io/badge/platform-macOS-lightgrey)
![Python](https://img.shields.io/badge/python-3.9%2B-blue)

武汉音乐学院新校区琴房预约监控工具。自动盯住预约页面的剩余可用数，在目标时段放房的瞬间自动完成分配，不用再手动刷新页面、盯着数字、拼手速。

当前版本 **v0.8.1**，每个版本的更新记录见 [Releases](https://github.com/1235840/Whcm_monitor/releases)。

## 功能特性

- **查得快**：两种方式同时查剩余琴房——直接向学校服务器要数据 + 打开页面看数字，哪个先回来用哪个；一种方式出问题，另一种照常工作
- **切换不卡顿**：提前准备好接下来几个时段的数据，时段一到立刻接上，不用现等加载
- **提前待命**：两个页面轮流待命，一个盯当前时段、一个提前准备下一时段，「开始自动分配」按钮随时能点
- **多账号一起抢**：可以同时用多个预约链接，支持所有账号同一时刻一起抢，或分梯队依次抢
- **高峰模式**：放房高峰期（大家抢同一时段时）用的专用模式，独立页面、独立目标，和平时的监控互不干扰，默认关闭
- **防抢错**：抢到的时段和想要的不一致时自动放弃；剩余数异常跳变时先核实，不误抢
- **自动恢复**：请求失败会自动重试、重新登录、重建连接，不会卡死，不需要手动处理
- **自动切日**：当天没有可用时段时，自动切到次日早上 7 点继续监控
- **状态一屏看清**：目标、模式、各链接和页面的状态都在终端面板里，显示整齐不刷屏
- **诊断日志**：自动生成日志文件，万一出问题，打开就能看出卡在哪一步
- **一键启动**：双击 `piano_monitor.command` 即可，自动补齐运行环境，并自动启动同文件夹里最新版的程序

## 快速开始

1. 下载最新版的两个文件放到同一个文件夹：仓库首页的 `piano_monitor.py` + `piano_monitor.command`，或 [Releases](https://github.com/1235840/Whcm_monitor/releases/latest) 里的 `piano_monitor_版本号.py` + `piano_monitor.command`
2. 双击 `piano_monitor.command`。首次运行会自动检查并安装缺少的环境（需要联网，约 3–10 分钟），之后启动很快
3. 按提示粘贴琴房预约链接；第一次需要在打开的浏览器窗口里登录学校站点，登录状态会被记住
4. 设置目标时段与目标剩余数，程序开始监控；达到目标时自动点击「开始自动分配」

> 首次打开若提示「无法验证开发者」：右键点击 `piano_monitor.command` → 打开 → 打开（只需一次）。
> 若双击没有反应：打开终端，输入 `chmod +x ` 后把 `piano_monitor.command` 拖进终端窗口，按回车，再双击。

想用旧版本？每个版本都在 [Releases](https://github.com/1235840/Whcm_monitor/releases) 里独立发布，下载对应版本的两个文件即可，启动器会自动启动同文件夹内版本号最高的程序。

## 常用命令

运行中在终端输入命令后按回车：

| 命令 | 作用 |
| --- | --- |
| `?` / `m` / `i` | 查看完整功能状态与快捷键面板 |
| `p` / `h` / `r` / `q` | 暂停 / 挂起 / 继续 / 退出 |
| `s 15:30` | 改开始时间（立即打断旧的设置流程并切换） |
| `tabs 10`、`tabs +3`、`tabs -2` | 动态增减监控页面数量 |
| `link add <链接>` / `link del <编号>` | 添加 / 移除并发预约链接 |
| `salvo sync` / `salvo spread` | 多账号配合方式：一起抢 / 分梯队抢 |
| `lead 0-3` | 调整多账号一起抢的提前量 |
| `t` / `pt` / `room` / `floor` / `date` / `peak` | 目标数 / 高峰目标 / 琴型 / 下限 / 日期 / 高峰模式等设置 |
| `a` / `w` / `n` / `f` | 查询速度档位 |

完整命令与当前设置以面板（`?`）显示为准。

## 工作原理

程序用 Playwright 打开学校预约页面，自动完成时段、时长、琴型设置；查询剩余琴房时同时走两条路：一条直接向服务器要数据，一条打开页面点击查询。接下来几个时段的数据会提前准备好，时段一到立刻切换；订单页面提前待命，保证「开始自动分配」随时能点。所有设置保存在本地，下次启动自动恢复。

## 版本历史

| 版本 | 说明 |
| --- | --- |
| [v0.8.1](https://github.com/1235840/Whcm_monitor/releases/tag/v0.8.1) | 修复全员「暂无数据」时崩溃，启动器同步更新 |
| [v0.8.0](https://github.com/1235840/Whcm_monitor/releases/tag/v0.8.0) | 查询配比优化，剩余数异常跳变不误抢 |
| [v0.7.4](https://github.com/1235840/Whcm_monitor/releases/tag/v0.7.4) | 页面异常时自动刷新恢复 |
| [v0.7.3](https://github.com/1235840/Whcm_monitor/releases/tag/v0.7.3) | 提前备好后续时段数据，切换无空窗，防抢错时段 |
| [v0.7.1](https://github.com/1235840/Whcm_monitor/releases/tag/v0.7.1) | 多个账号一起抢，默认同一时刻触发 |
| [v0.6.0](https://github.com/1235840/Whcm_monitor/releases/tag/v0.6.0) | 两种查询方式并行，出问题自动恢复，带诊断日志 |
| [v0.5.3](https://github.com/1235840/Whcm_monitor/releases/tag/v0.5.3) | 状态面板、高峰/普通双目标、自动切日 |
| [v0.4.3](https://github.com/1235840/Whcm_monitor/releases/tag/v0.4.3) | 多页面同时设置，时间选择更稳 |
| [v0.4.2](https://github.com/1235840/Whcm_monitor/releases/tag/v0.4.2) | 高峰模式、设置自动保存、预约核验与取消 |
| [v0.1.1](https://github.com/1235840/Whcm_monitor/releases/tag/v0.1.1) | 基础版：多页面轮流查询，自动抢房 |

## 常见问题

**双击启动器没反应？**
多半是下载后 `.command` 文件丢了可执行权限。按上面快速开始里的 `chmod +x` 方法处理一次即可。

**需要自己装 Python 吗？**
不需要。启动器会先检查电脑上已有的 Python / Playwright / 浏览器，只安装缺少的，不需要密码。

**登录状态会过期吗？**
登录保存在本地浏览器配置里，一般不用重复登录；失效时程序会提示重新登录。

**抢错时段怎么办？**
程序会核对抢到的时段和目标是否一致，不一致自动放弃；真订错了可用取消功能退掉，再重新监控。

## 说明

个人自用工具，针对武汉音乐学院新校区琴房预约页面开发。页面结构或接口变化可能导致失效，届时看诊断日志定位。
