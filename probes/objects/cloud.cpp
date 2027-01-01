// samples/geometry/cloud.wax in C++, as people would write it, with wax's own random numbers (splitmix64)
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <vector>
struct Point { double x, y, z; };
static Point operator+(Point a, Point b) { return {a.x + b.x, a.y + b.y, a.z + b.z}; }
static Point operator-(Point a, Point b) { return {a.x - b.x, a.y - b.y, a.z - b.z}; }
static double length(Point p) { return std::sqrt(p.x * p.x + p.y * p.y + p.z * p.z); }
static uint64_t state = 7;
static double random_float() {
	uint64_t z = (state += 0x9e3779b97f4a7c15);
	z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9;
	z = (z ^ (z >> 27)) * 0x94d049bb133111eb;
	return double((z ^ (z >> 31)) >> 11) * 0x1p-53;
}
static Point center(const std::vector<Point>& points) {
	Point sum{0, 0, 0};
	for (Point p : points) sum = sum + p;
	double n = points.size();
	return {sum.x / n, sum.y / n, sum.z / n};
}
static int near(const std::vector<Point>& points, Point place) {
	int found = 0;
	for (Point p : points) found += length(p - place) < 0.05;
	return found;
}
int main() {
	std::vector<Point> cloud;
	for (int i = 0; i < 1000000; i++) { double x = random_float(), y = random_float(), z = random_float(); cloud.push_back({x, y, z}); }
	Point wind{0.01, 0.02, -0.01};
	int found = 0;
	for (int gust = 0; gust < 10; gust++) {
		std::vector<Point> moved;
		moved.reserve(cloud.size());
		for (Point p : cloud) moved.push_back(p + wind);
		cloud = std::move(moved);
		found += near(cloud, center(cloud));
	}
	Point middle = center(cloud);
	printf("the center is at %.3f, %.3f, %.3f\n%d points were near it\n", middle.x, middle.y, middle.z, found);
}
