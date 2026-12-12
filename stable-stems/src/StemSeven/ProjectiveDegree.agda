{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ProjectiveDegree where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed

private
  module JoinPower where
    -- Degree of a join map, expressed by its effect on maps into arbitrary
    -- loop spaces. Normalize the two axes, then use the two input formulas
    -- separately on the loops represented by the joining paths.
    open import Cubical.Foundations.GroupoidLaws
    open import Cubical.Data.Nat using (ℕ; zero; suc)
    open import Cubical.HITs.Join using (join; join∙; join→; inl; inr; push)
    open import StemSeven.CirclePower using (dbl; diag)

    pow : {X : Type₀} {e : X} → ℕ → (e ≡ e) → e ≡ e
    pow zero u = u
    pow (suc n) u = dbl (pow n u)

    Scales : (A : Pointed₀) → (typ A → typ A) → ℕ → Type₁
    Scales A d n = {X : Type₀} {e : X} (f : typ A → e ≡ e) → f (pt A) ≡ refl →
      (x : typ A) → f (d x) ≡ pow n (f x)

    private
      unit : {X : Type₀} {e : X} (n : ℕ) → refl {x = e} ≡ pow n refl
      unit zero = refl
      unit (suc n) = rUnit refl ∙ cong dbl (unit n)

      diagonal : {X : Type₀} {e : X} (n : ℕ) (q : Path (e ≡ e) refl refl) →
        PathP (λ i → unit {e = e} n i ≡ unit n i) (pow n q) (cong (pow n) q)
      diagonal zero q = refl
      diagonal {e = e} (suc n) q = compPathP' {B = λ v → v ≡ v}
        {p = rUnit (refl {x = e})} {q = cong dbl (unit n)}
        (diag (pow n q)) (λ i → cong dbl (diagonal n q i))

      module Normal (A B : Pointed₀) {X : Type₀} {e : X}
        (f : join (typ A) (typ B) → e ≡ e) (p : f (inl (pt A)) ≡ refl) where
        a₀ = pt A
        b₀ = pt B
        q : (a : typ A) (b : typ B) → f (inl a) ≡ f (inr b)
        q a b = cong f (push a b)
        right : (b : typ B) → f (inr b) ≡ refl
        right b = sym (q a₀ b) ∙ p
        left : (a : typ A) → f (inl a) ≡ refl
        left a = q a b₀ ∙ right b₀

        loop : typ A → typ B → Path (e ≡ e) refl refl
        loop a b = sym (left a) ∙∙ q a b ∙∙ right b

        back : (b : typ B) → q a₀ b ∙ right b ≡ p
        back b = assoc (q a₀ b) _ _ ∙ cong (_∙ p) (rCancel (q a₀ b)) ∙ sym (lUnit p)

        at-left : (b : typ B) → loop a₀ b ≡ refl
        at-left b = doubleCompPath≡compPath _ _ _ ∙ cong₂ _∙_ (cong sym (back b₀)) (back b) ∙ lCancel p
        at-right : (a : typ A) → loop a b₀ ≡ refl
        at-right a = doubleCompPath≡compPath _ _ _ ∙ lCancel (left a)

        straight : join (typ A) (typ B) → e ≡ e
        straight (inl _) = refl
        straight (inr _) = refl
        straight (push a b i) = loop a b i

        change : (z : join (typ A) (typ B)) → f z ≡ straight z
        change (inl a) = left a
        change (inr b) = right b
        change (push a b j) i = doubleCompPath-filler (sym (left a)) (q a b) (right b) i j

        module Apply (d : typ A → typ A) (h : typ B → typ B) (n : ℕ)
          (first : Scales A d n) (second : Scales B h 1) where
          both : (a : typ A) (b : typ B) → loop (d a) (h b) ≡ pow (suc n) (loop a b)
          both a b = second (loop (d a)) (at-right (d a)) b
            ∙ cong dbl (first (λ v → loop v b) (at-left b) a)

          act : (z : join (typ A) (typ B)) → straight (join→ d h z) ≡ pow (suc n) (straight z)
          act (inl _) = unit (suc n)
          act (inr _) = unit (suc n)
          act (push a b j) i =
            (_◁_ {A = λ l → unit {e = e} (suc n) l ≡ unit (suc n) l}
              (both a b) (diagonal (suc n) (loop a b))) i j

    abstract
      combine : (A B : Pointed₀) (d : typ A → typ A) (h : typ B → typ B) (n : ℕ)
        → Scales A d n → Scales B h 1 → Scales (join∙ A B) (join→ d h) (suc n)
      combine A B d h n first second f p z = N.change (join→ d h z)
        ∙ N.Apply.act d h n first second z ∙ cong (pow (suc n)) (sym (N.change z))
        where
        module N = Normal A B f p

-- The tensor-square operation acts on the n-th obstruction by
-- 2^(n+1). The computation works directly on representatives and
-- uses no sign or degree convention for the attaching sphere.
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙; ptSn; isConnectedPathSⁿ)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import TorusSmallRestriction using (BT)
open import StemSeven.ProjectiveExtension using (module CP; L; power; attach; obs; module Sphere)
open import StemSeven.ProjectiveDouble using (α; square; D; projection; total; coord-natural)
open import StemSeven.ProjectiveThree using (power-add)
open JoinPower using (Scales; combine; pow)
import StemSeven.CirclePower as Circle
import StemSeven.ProjectiveAddition as Add

factor : ℕ → ℕ
factor zero = 1
factor (suc n) = factor n + factor n

private
  loose : (v : L) → PT.∥ v ≡ refl ∥₁
  loose v = Tr.rec PT.squash₁ PT.∣_∣₁ (fst (isConnectedPath 1
    (isConnectedSubtr 2 1 (isConnectedPathSⁿ 2 (ptSn 3) (ptSn 3))) v refl))

  times : (n : ℕ) (x : L) → pow n x ≡ power (factor n) x
  times zero x = rUnit x
  times (suc n) x = cong₂ _∙_ (times n x) (times n x) ∙ power-add (factor n) (factor n) x

  A : ℕ → Pointed₀
  A n = CP.coordinates n (pt BT) , CP.coordinate-point n

  scales : (n : ℕ) → Scales (A n) (D n) (suc n)
  scales zero = Circle.scale
  scales (suc n) = combine (A n) (Ω BT) (D n) α (suc n) (scales n) Circle.scale

  module On (n : ℕ) (f : CP.HP n → L) where
    chart = CP.total-coordinates n
    F : typ (A n) → L
    F = f ∘ CP.projection n ∘ invEq chart

    at : (u : CP.Total n) → F (fst chart u) ≡ f (CP.projection n u)
    at u = cong (f ∘ CP.projection n) (retEq chart u)

    over : F (pt (A n)) ≡ refl → (u : CP.Total n) →
      f (square n (CP.projection n u)) ≡ power (factor (suc n)) (f (CP.projection n u))
    over c u = cong f (sym (projection n u)) ∙ sym (at (total n u))
      ∙ cong F (coord-natural n u) ∙ scales n F c (fst chart u)
      ∙ times (suc n) (F (fst chart u)) ∙ cong (power (factor (suc n))) (at u)

abstract
  degree-all : (n : ℕ) (f : CP.HP n → L) → obs n (f ∘ square n)
    ≡ pos (factor (suc n)) ℤ[ π'Gr (suc (n + n)) (S₊∙ 3) ]· obs n f
  degree-all n f = PT.rec (ST.squash₂ _ _) (λ c →
    cong (Sphere.value (n + n)) (funExt λ x → U.over c
      (invEq (StemSeven.ProjectiveExtension.total n) x)) ∙ Add.scale n (factor (suc n)) f)
    (loose (U.F (pt (A n))))
    where
    module U = On n f

  degree : (f : CP.HP 3 → L) → obs 3 (f ∘ square 3) ≡ pos 16 ℤ[ π'Gr 7 (S₊∙ 3) ]· obs 3 f
  degree = degree-all 3

  degree-four : (f : CP.HP 4 → L) → obs 4 (f ∘ square 4) ≡ pos 32 ℤ[ π'Gr 9 (S₊∙ 3) ]· obs 4 f
  degree-four = degree-all 4
