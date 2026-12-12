{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HigherLoopCell where

-- Compare maps on CP⁴ with the same restriction to CP¹. The successive
-- quotient spheres have dimensions 4, 6, 8. In the last step use the
-- exponent of π₉(S⁸) after restriction along the final attaching sphere.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPath)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; rCancel)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Susp using (Susp; north; south; merid; congSuspEquiv)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.ProjectiveExtension using (module CP; total; attach)
open import StemSeven.ProjectiveFour using (bottom)
open import StemSeven.NineEight using (any)
import HalfSmashAxisHomotopy as Half

-- Factor the map through the actual cell quotient, at any pointed target.
module Factor (n : ℕ) {Y : Pointed₀} (f : CP.HP (suc n) → typ Y)
  (nul : (z : CP.HP n) → f (CP.inclusion n z) ≡ pt Y) where
  chart = CP.Successor.successor n
  cell = P.Pushout (CP.projection n) (λ _ → tt)
  sphere = congSuspEquiv (total n)

  g : cell → typ Y
  g = f ∘ invEq chart
  base : (z : CP.HP n) → g (P.inl z) ≡ pt Y
  base z = cong f (retEq chart (CP.inclusion n z)) ∙ nul z

  collapse : cell → Susp (CP.Total n)
  collapse (P.inl _) = north
  collapse (P.inr _) = south
  collapse (P.push a i) = merid a i

  r : Susp (CP.Total n) → typ Y
  r north = pt Y
  r south = g (P.inr tt)
  r (merid a i) = (sym (base (CP.projection n a)) ∙ cong g (P.push a)) i

  compare : (v : cell) → g v ≡ r (collapse v)
  compare (P.inl z) = base z
  compare (P.inr _) = refl
  compare (P.push a i) j = compPath-filler' (sym (base (CP.projection n a))) (cong g (P.push a)) j i

  quotient : CP.HP (suc n) → S₊ (suc (suc (n + n)))
  quotient = fst sphere ∘ collapse ∘ fst chart
  through : S₊ (suc (suc (n + n))) → typ Y
  through = r ∘ invEq sphere
  triangle : (v : CP.HP (suc n)) → f v ≡ through (quotient v)
  triangle v = cong f (sym (retEq chart v)) ∙ compare (fst chart v)
    ∙ cong r (sym (retEq sphere (collapse (fst chart v))))

module At (B : Pointed₀) (loose : (b : typ (Ω B)) → T.∥ b ≡ refl ∥₁) where
  Y = Ω B
  W = typ Y
  twice : W → W
  twice x = x ∙ x

  private
    module Sphere (n : ℕ) where
      module Pairs = Half.Axes Y Y n
      mul : (Y ×∙ Y) →∙ Y
      mul = (λ p → fst p ∙ snd p) , sym (rUnit refl)

      double : (f : S₊∙ (suc n) →∙ Y) → mul ∘∙ Pairs.pair f f ≡ ∙Π f f
      double f = cong (mul ∘∙_) (sym (Pairs.pair-splits f f))
        ∙ ∙Π∘∙ n (Pairs.pair f 1Π) (Pairs.pair 1Π f) mul
        ∙ cong₂ ∙Π (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x → sym (rUnit (fst f x))))
                    (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ x → sym (lUnit (fst f x))))

      abstract
        extract : (f : S₊∙ (suc n) →∙ Y) →
          pos 2 ℤ[ π'Gr n Y ]· ST.∣ f ∣₂ ≡ 1π' _ →
          T.∥ ((x : S₊ (suc n)) → twice (fst f x) ≡ refl) ∥₁
        extract f killed = T.map (λ p x → cong (λ z → fst z x) p)
          (Iso.fun (ST.PathIdTrunc₀Iso {a = mul ∘∙ Pairs.pair f f} {b = const∙ _ _})
            (cong ST.∣_∣₂ (double f) ∙ sym (cong (·π' n ST.∣ f ∣₂) (π'-rUnit n ST.∣ f ∣₂)) ∙ killed))

    top : (t : S₊ 9 → S₊ 8) (u : S₊ 8 → W) → T.∥ ((x : S₊ 9) → twice (u (t x)) ≡ refl) ∥₁
    top t u = T.rec T.squash₁ step (loose (u b))
      where
      b = t (ptSn 9)
      v : S₊∙ 9 →∙ (S₊ 8 , b)
      v = t , refl
      step : u b ≡ refl → T.∥ ((x : S₊ 9) → twice (u (t x)) ≡ refl) ∥₁
      step p = Sphere.extract 8 ((u , p) ∘∙ v) (sym (homPresℤ· h ST.∣ v ∣₂ (pos 2))
        ∙ cong (fst h) (any b ST.∣ v ∣₂) ∙ IsGroupHom.pres1 (snd h))
        where h = π'∘∙Hom {A = S₊ 8 , b} {B = Y} 8 (u , p)

  module With (four : (x : π' 4 Y) → pos 2 ℤ[ π'Gr 3 Y ]· x ≡ 1π' 4)
    (six : isContr (π' 6 Y)) where
    private
      first : (d : CP.HP 2 → W) → ((x : CP.HP 1) → d (CP.inclusion 1 x) ≡ refl) →
        T.∥ ((x : CP.HP 2) → twice (d x) ≡ refl) ∥₁
      first d h = T.rec T.squash₁ (λ p → T.map
        (λ q x → cong twice (F.triangle x) ∙ q (F.quotient x))
        (Sphere.extract 3 (F.through , p) (four _))) (loose (F.through (ptSn 4)))
        where module F = Factor 1 {Y} d h

      middle : (d : CP.HP 3 → W) → ((x : CP.HP 2) → d (CP.inclusion 2 x) ≡ refl) →
        T.∥ ((x : CP.HP 3) → d x ≡ refl) ∥₁
      middle d h = T.rec T.squash₁ (λ p → T.map (λ q x →
        F.triangle x ∙ cong (λ z → fst z (F.quotient x)) q)
        (Iso.fun (ST.PathIdTrunc₀Iso {a = F.through , p} {b = const∙ _ _})
          (isContr→isProp six _ _))) (loose (F.through (ptSn 6)))
        where module F = Factor 2 {Y} d h

      last : (d : CP.HP 4 → W) → ((x : CP.HP 3) → d (CP.inclusion 3 x) ≡ refl) →
        T.∥ ((a : S₊ 9) → twice (d (attach 4 a)) ≡ refl) ∥₁
      last d h = T.map (λ q a → cong twice (F.triangle (attach 4 a)) ∙ q a)
        (top (F.quotient ∘ attach 4) F.through)
        where module F = Factor 3 {Y} d h

    abstract
      vanishing : (d : CP.HP 4 → W) → ((x : CP.HP 1) → d (bottom x) ≡ refl) →
        T.∥ ((a : S₊ 9) → twice (twice (d (attach 4 a))) ≡ refl) ∥₁
      vanishing d h = T.rec T.squash₁ (λ q → T.rec T.squash₁ (last (twice ∘ d))
        (middle (twice ∘ d ∘ CP.inclusion 3) q)) (first (d ∘ CP.inclusion 3 ∘ CP.inclusion 2) h)
