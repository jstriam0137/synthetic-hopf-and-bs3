{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.ShiftedSquareGroupRead where
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
import HopfInvariantOne.Geometry.DyadicSpanReflection as Span
import HopfInvariantOne.Geometry.GradedSquareSpan as Gr
open Gr.SquareGroups
open Gr.SquareMap

inflate : (n d : ℕ) (M : Gr.SquareGroups) → M .groups (n + d) .fst → Span.shiftBy n M .groups d .fst
inflate zero d M x = x
inflate (suc n) d M x = inflate n d (Gr.shift M) x
deflate : (n d : ℕ) (M : Gr.SquareGroups) → Span.shiftBy n M .groups d .fst → M .groups (n + d) .fst
deflate zero d M x = x
deflate (suc n) d M x = deflate n d (Gr.shift M) x
ret : (n d : ℕ) (M : Gr.SquareGroups) (x : Span.shiftBy n M .groups d .fst) → inflate n d M (deflate n d M x) ≡ x
ret zero d M x = refl
ret (suc n) d M x = ret n d (Gr.shift M) x

preserves : (n d : ℕ) {M N : Gr.SquareGroups} (f : Gr.SquareMap M N) (x : M .groups (n + d) .fst) →
  Span.shiftMap n f .component d .fst (inflate n d M x) ≡ inflate n d N (f .component (n + d) .fst x)
preserves zero d f x = refl
preserves (suc n) d f x = preserves n d (Gr.shift-map f) x

reflects : (n d : ℕ) {M N : Gr.SquareGroups} (f : Gr.SquareMap M N)
  (inj : (x y : M .groups (n + d) .fst) → f .component (n + d) .fst x ≡ f .component (n + d) .fst y → x ≡ y)
  (x y : Span.shiftBy n M .groups d .fst) → Span.shiftMap n f .component d .fst x ≡ Span.shiftMap n f .component d .fst y → x ≡ y
reflects zero d f inj = inj
reflects (suc n) d f inj = reflects n d (Gr.shift-map f) inj
