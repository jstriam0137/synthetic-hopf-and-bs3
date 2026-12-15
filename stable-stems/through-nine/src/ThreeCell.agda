{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThreeCell where

-- A null composite extends the outer map over the inner map's cone.
-- Its cofiber has positive cells in degrees n, n + u, and n + u + v.
-- Detect the first square by restriction and the second by the connecting map.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-zero; +-suc)
open import Cubical.Data.Nat.Order using (_≤_; _<_; suc-≤-suc; suc-<; <-+ˡ; <-trans; <→≢)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Pushout.Base using (inr)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; coHomHom∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; cofiber-extension∙; cofiber-map∙)
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import HopfInvariantOne.Geometry.SphereConeRestriction as Restrict
import HopfInvariantOne.Geometry.InitialCoordinateParity as Parity
open import HopfInvariantOne.Geometry.SuspendedSqWitness using (Witness)
import HopfInvariantOne.Geometry.DetectedSquareOnBottom as Detect
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural; module Connecting)

private
  H : ℕ → Pointed₀ → Type₀
  H n A = coHomRed n ℤ/2 A

  -- A gap on both sides of the cofiber term forces vanishing there.
  gap : {A B : Pointed₀} (f : A →∙ B) (d : ℕ)
    → ((x : H d A) → x ≡ 0ₕ∙ d)
    → ((x : H (suc d) B) → x ≡ 0ₕ∙ (suc d))
    → (x : H (suc d) (PointedArrow.Cofiber f)) → x ≡ 0ₕ∙ (suc d)
  gap f d left right x = PT.rec (ST.squash₂ _ _)
    (λ { (y , p) → sym p ∙ cong (L.connecting .fst) (left y) ∙ IsGroupHom.pres1 (L.connecting .snd) })
    (L.kernel-quotient-image-connecting x (right _))
    where module L = LES.Sequence f ℤ/2 d

  grows : (m : ℕ) {d : ℕ} → 0 < d → m < m + d
  grows m {d} pos = subst (_< m + d) (+-zero m) (<-+ˡ pos)

-- Only these consequences of the Adem relations are needed on the bottom class.
Relation : (n u v : ℕ) → Type₁
Relation n u v = {X : Pointed₀} (x : H n X)
  → ((d : ℕ) → 0 < d → d < u → SqRed⁺ n d x ≡ 0ₕ∙ (n + d))
  → SqRed⁺ (n + u) v (SqRed⁺ n u x) ≡ 0ₕ∙ ((n + u) + v)

-- The first gap must exceed one so that the bottom class lifts across
-- the extension. Writing its degree as 3 + k keeps the predecessors
-- in the two cofiber sequences definitionally aligned.
module Test (k u v : ℕ) (u>1 : 1 < u) (v⁺ : 0 < v)
  (f : S₊∙ (2 + (k + u)) →∙ S₊∙ (3 + k))
  (g : S₊∙ (1 + ((k + u) + v)) →∙ S₊∙ (2 + (k + u)))
  {i : u ≤ 3 + k} {j : v ≤ 2 + (k + u)}
  (first : Witness (PointedArrow.Cofiber f) (3 + k) u i)
  (second : Witness (PointedArrow.Cofiber g) (2 + (k + u)) v j) where
  private
    b = k + u
    c = b + v
    n = 3 + k
    m = 2 + b
    spaced : suc k < b
    spaced = subst (_< b) (+-suc k 0 ∙ cong suc (+-zero k)) (<-+ˡ u>1)

    k<b : k < b
    k<b = suc-< spaced

    b<c : b < c
    b<c = grows b v⁺

    module F = PointedArrow f
    module G = PointedArrow g
    module First = Detect.At (suc k) (suc b) u (suc-≤-suc (suc-≤-suc k<b)) i f
    module Second = Detect.At b c v (suc-≤-suc b<c) j g
    module P = Parity.Sphere (suc k)
    base : H n (S₊∙ n)
    base = ST.∣ P.I.fundamental ∣₂

    below : (e : ℕ) → e < b → (x : H (2 + e) G.Cofiber) → x ≡ 0ₕ∙ (2 + e)
    below e low = gap g (suc e)
      (Sphere.Initial.other-degree c e (<→≢ (suc-≤-suc (<-trans low b<c))))
      (Sphere.Initial.other-degree (suc b) (suc e) (<→≢ (<-+ˡ {k = 2} low)))

    above : (e : ℕ) → k < e → (x : H (3 + e) (S₊∙ n)) → x ≡ 0ₕ∙ (3 + e)
    above e high = Sphere.Initial.other-degree (2 + k) (2 + e)
      (λ p → <→≢ (<-+ˡ {k = 3} high) (sym p))

  module Extension (null : (a : typ (S₊∙ (suc c))) → f .fst (g .fst a) ≡ pt (S₊∙ n)) where
    private
      d : G.Cofiber →∙ S₊∙ n
      d = cofiber-extension∙ (g .fst) (pt (S₊∙ n)) (f .fst) (λ a → sym (null a))
      module D = PointedArrow d
      module L = LES.Sequence d ℤ/2 m
      module U = LES.Sequence d ℤ/2 (m + v)

      lower : F.Cofiber →∙ D.Cofiber
      lower = cofiber-map∙ (f .fst) (d .fst) inr (λ x → x) (λ _ → refl)

      restrict : (x : H n D.Cofiber) → coHomFun∙ n F.quotient (coHomFun∙ n lower x)
        ≡ coHomFun∙ n D.quotient x
      restrict x = Exact.Functor.compose ℤ/2 n F.quotient lower x
        ∙ Exact.Functor.homotopy ℤ/2 n (lower ∘∙ F.quotient) D.quotient (λ _ → refl) x

      between : (a : ℕ) → 0 < a → a < u → (x : H (n + a) D.Cofiber) → x ≡ 0ₕ∙ (n + a)
      between a pos low = gap d (2 + (k + a))
        (below (k + a) (<-+ˡ low)) (above (k + a) (grows k pos))

      -- Restrict to the two lower cells to detect Sqᵘ.
      square-middle : (x : H n D.Cofiber) → coHomFun∙ n D.quotient x ≡ base
        → ¬ (SqRed⁺ n u x ≡ 0ₕ∙ (n + u))
      square-middle x hx zero = First.detects first (coHomFun∙ n lower x)
        (λ q → P.fundamental-nonzero (sym hx ∙ sym (restrict x) ∙ q))
        (sym (SqRed⁺-natural n u lower x) ∙ cong (coHomFun∙ (n + u) lower) zero
          ∙ IsGroupHom.pres1 (coHomHom∙ (n + u) lower .snd))

      top-gap : (x : H (m + v) (S₊∙ n)) → x ≡ 0ₕ∙ (m + v)
      top-gap = Sphere.Initial.other-degree (2 + k) (suc c)
        (λ p → <→≢ (<-+ˡ {k = 2} (<-trans spaced b<c)) (sym p))

      -- On the two upper cells, Sqᵛ commutes with the connecting map.
      square-upper : (y : H m G.Cofiber) → ¬ (y ≡ 0ₕ∙ m)
        → ¬ (SqRed⁺ (n + u) v (L.connecting .fst y) ≡ 0ₕ∙ ((n + u) + v))
      square-upper y nz zero = Second.detects second y
        (λ p → nz (Restrict.At.kernel-zero b c (<→≢ (suc-≤-suc b<c)) g y p))
        (U.connecting-injective-if-restriction-zero
          (λ x → cong (coHomFun∙ (m + v) d) (top-gap x)
            ∙ IsGroupHom.pres1 (coHomHom∙ (m + v) d .snd))
          (SqRed⁺ m v y) (sym (Connecting.Sq-connecting d m v y) ∙ zero))

      obstruction : Relation n u v → (x : H n D.Cofiber) → coHomFun∙ n D.quotient x ≡ base → ⊥
      obstruction adem x hx = PT.rec isProp⊥
        (λ { (y , p) → square-upper y
          (λ q → square-middle x hx (sym p ∙ cong (L.connecting .fst) q ∙ IsGroupHom.pres1 (L.connecting .snd)))
          (cong (SqRed⁺ (n + u) v) p ∙ adem x (λ a pos low → between a pos low _)) })
        (L.kernel-quotient-image-connecting (SqRed⁺ n u x) (above b k<b _))

    abstract
      impossible : Relation n u v → ⊥
      impossible adem = PT.rec isProp⊥ (λ { (x , hx) → obstruction adem x hx })
        (Exact.Exact.kernel-to-image d ℤ/2 n base (below (suc k) spaced _))

  abstract
    nonzero : Relation n u v → ¬ (ST.∣ f ∘∙ g ∣₂ ≡ 1π' (suc c) {A = S₊∙ n})
    nonzero adem p = PT.rec isProp⊥
      (λ q → Extension.impossible (funExt⁻ (cong fst q)) adem)
      (Iso.fun ST.PathIdTrunc₀Iso p)
