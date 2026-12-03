{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ColoredCobarHomogeneousRows where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Data.List.Base using (List)
import Cubical.Data.Vec.Base as Vec
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Algebra.ColoredMarkedGaps using (Subset; none; omit; use; Gaps; divide; retain; write-parts)
open import HopfInvariantOne.Algebra.ColoredCobarVertexDegree using (vertices)
open import HopfInvariantOne.Algebra.ColoredCobarWeight using (All)
import HopfInvariantOne.Algebra.ColoredCobarBundledRows as Counts
import HopfInvariantOne.Algebra.ColoredCobarBundledMatrix as Matrix
import HopfInvariantOne.Algebra.ColoredCobarSlotWeights as Weight
import HopfInvariantOne.Algebra.ColoredCobarBundledOperators as Op
import HopfInvariantOne.Algebra.FiniteCochainSupportedFunctions as Support

vertices-parts : ∀ {m k v} (p : Subset m v) (g : Gaps v k) → vertices (write-parts p g) ≡ v
vertices-parts none none = refl
vertices-parts (omit p) g = vertices-parts p g
vertices-parts (use p) (divide g) = cong suc (vertices-parts p g)
vertices-parts (use p) (retain g) = cong suc (vertices-parts p g)

module At (A : Type₀) (weight : A → ℕ) (combine : A → A → List A)
  (preserves : ∀ a b → All (λ z → weight z ≡ weight a + weight b) (combine a b)) (V : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd)) (m : ℕ) where
  module O = Op.At A weight combine preserves V twice m
  module M = Matrix.At A combine V twice m
  module F = M.B.F
  module W = M.W
  module K = O.K
  module T = Weight.At A weight V zero
  private
    commute-subst : ∀ {j k} (p : j ≡ k) (f : ∀ i → F.Q.W m i → F.Q.W m i) (x : F.Q.W m j) → subst (F.Q.W m) p (f j x) ≡ f k (subst (F.Q.W m) p x)
    commute-subst {j} p f x = J (λ k e → subst (F.Q.W m) e (f j x) ≡ f k (subst (F.Q.W m) e x))
      (substRefl {B = F.Q.W m} _ ∙ sym (cong (f j) (substRefl {B = F.Q.W m} x))) p
    wt-words : ∀ {s r} (g : Gaps (suc s) (suc r)) (as : Vec.Vec A r) → K.W.W.wt as ≡ T.weight-of (W.word g as)
    wt-words (divide none) Vec.[] = refl
    wt-words (divide (divide g)) (a Vec.∷ as) = cong (weight a +_) (wt-words (divide g) as)
    wt-words (divide (retain g)) (a Vec.∷ as) = cong (weight a +_) (wt-words (retain g) as)
    wt-words (retain (divide g)) as = wt-words (divide g) as
    wt-words (retain (retain g)) as = wt-words (retain g) as
    count-pack : ∀ {s} (p : Subset m (suc s)) (q : W.Categorized s) → vertices (W.pack p q .snd .fst) ≡ suc s
    count-pack p (r , g , as) = vertices-parts p g
    weight-pack : ∀ {s} (p : Subset m (suc s)) (q : W.Categorized s) → K.W.W.wt (W.pack p q .snd .snd) ≡ T.weight-of (W.to-word q)
    weight-pack p (r , g , as) = wt-words g as
    at-degree : ∀ {j n k} deg (c : F.Colored j n) (i : Counts.In j n k) as x →
      M.B.at (K.D.selectC deg j n c) i as x ≡ K.D.gate (deg (vertices x)) (M.B.at c i as x)
    at-degree deg (v , vs) (Counts.first p) as x = cong (λ h → h as x) (commute-subst p (λ i f ts y → K.D.gate (deg (vertices y)) (f ts y)) v)
    at-degree deg (v , vs) (Counts.later i) as x = at-degree deg vs i as x
    at-weight : ∀ {j n k} wt (c : F.Colored j n) (i : Counts.In j n k) as x →
      M.B.at (K.W.cutC wt j n c) i as x ≡ K.W.W.gate (wt (K.W.W.wt as)) (M.B.at c i as x)
    at-weight wt (v , vs) (Counts.first p) as x = cong (λ h → h as x) (commute-subst p (λ i f ts y → K.W.W.gate (wt (K.W.W.wt ts)) (f ts y)) v)
    at-weight wt (v , vs) (Counts.later i) as x = at-weight wt vs i as x

  module Tests (d w : ℕ → Bool) where
    by-degree by-weight : W.ColoredWord m → Bool
    by-degree z = d (suc (z .fst))
    by-weight z = w (T.weight-of (z .snd .snd))
    module S = Support.At (W.ColoredWord m) V by-degree by-weight
    private
      same-d : ∀ b x → K.D.gate b x ≡ S.gate b x
      same-d Cubical.Data.Bool.Base.false x = refl
      same-d Cubical.Data.Bool.Base.true x = refl
      same-w : ∀ b x → K.W.W.gate b x ≡ S.gate b x
      same-w Cubical.Data.Bool.Base.false x = refl
      same-w Cubical.Data.Bool.Base.true x = refl
    first : ∀ c z → M.read (O.degreeC d .fst c) z ≡ S.gate (by-degree z) (M.read c z)
    first c (s , p , us) = at-degree d c (Counts.inside x) as x ∙ same-d _ _
      ∙ cong (λ k → S.gate (d k) (M.B.view c (W.pack p q))) (count-pack p q)
      where
      q = W.categorize us
      x = W.pack p q .snd .fst
      as = W.pack p q .snd .snd
    second : ∀ c z → M.read (O.weightC w .fst c) z ≡ S.gate (by-weight z) (M.read c z)
    second c (s , p , us) = at-weight w c (Counts.inside x) as x ∙ same-w _ _
      ∙ cong (λ k → S.gate (w k) (M.B.view c (W.pack p q))) (weight-pack p q ∙ cong T.weight-of (W.restore-word us))
      where
      q = W.categorize us
      x = W.pack p q .snd .fst
      as = W.pack p q .snd .snd
    module Slice = S.Coordinates O.C M.coordinates (O.degreeC d) (O.weightC w) first second
    open Slice public using (equivalence)
