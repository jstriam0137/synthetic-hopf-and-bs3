{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbePairGysin where

-- Use the circle bundle and the Gysin sequence to split a class into its
-- restriction and a multiple of the Euler class.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-comm; isSetℕ; module PlusBis)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.HITs.Susp.Base using (Susp∙; south)
open import Cubical.HITs.S1 using (S¹; isGroupoidS¹)
open import Cubical.HITs.Truncation using (truncIdempotent≃)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂; squash₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2CommRing; ℤ/2Ring)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.ZCohomology.Properties using (isConnectedKn; Kn≃ΩKn+1)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; 0ₕ)
open import Cubical.Cohomology.EilenbergMacLane.Gysin using (module GysinCon; module genThom)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Homotopy.EilenbergMacLane.CupProduct using (_⌣ₖ_)
open import HopfInvariantOne.SteenrodSource.CupArithmetic using (mul; mul-source; mul-comm)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import HopfInvariantOne.Geometry.DeloopConnectivity using (connected-sigma)
open import TowerProbeBase using (module I; B)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomGr)
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (+ₖ≡id-ℤ/2)
open PlusBis
open IsGroupHom

X = typ B
Y = typ I.Z
H : ℕ → Type₀
H d = coHom d ℤ/2 X
M : ℕ → Type₀
M d = coHom d ℤ/2 Y

private
  P : X → Type₀
  P x = pt I.Z ≡ fst x
  loop : P (pt B) ≃ S¹
  loop = compEquiv (invEquiv (Kn≃ΩKn+1 {n = 1})) (truncIdempotent≃ 3 isGroupoidS¹)
  c : isConnected 3 X
  c = connected-sigma {A = Y} {B = λ _ → Y} 3 (isConnectedKn 1) (λ _ → isConnectedKn 1)
  module G = GysinCon B P c ℤ/2CommRing 1 loop
  module Tm = genThom B (λ b → Susp∙ (P b)) c ℤ/2CommRing 2 (G.Q≃ 1 G.eq) using (c; c-id)
  embed : Y → X
  embed y = pt I.Z , y
  s : X → G.E
  s x = embed (snd x) , refl
  retract : (x : G.E) → s (fst x) ≡ x
  retract ((x , y) , p) i = (p i , y) , λ j → p (i ∧ j)
  module U (d : ℕ) = AbGroupStr (snd (coHomGr d ℤ/2 G.E))

  abstract
    onto : (n : ℕ) (u : coHom n ℤ/2 G.E) → isInIm (G.mapᵣ Tm.c-id n) u
    onto n = ST.elim (λ _ → isProp→isSet T.squash₁)
      (λ f → T.∣ ∣ (λ x → f (s x)) ∣₂ , cong ∣_∣₂ (funExt λ y → cong f (retract y)) ∣₁)

representative : X → EM ℤ/2 2
representative x = fst (Tm.c x) south

euler : H 2
euler = G.e Tm.c-id

fst-coord : (d : ℕ) → H d → M d
fst-coord d = ST.map (λ f z → f (embed z))

pull : (d : ℕ) → M d → H d
pull d = ST.map (λ f z → f (snd z))

module In (n : ℕ) where
  private
    t : 2 ≤ 2 + n
    t = n , +-comm n 2
    cup : EM ℤ/2 n → EM ℤ/2 2 → EM ℤ/2 (n +' 2)
    cup = _⌣ₖ_ {G'' = ℤ/2Ring} {n} {2}

    abstract
      shift : (p : n +' 2 ≡ 2 + n) (x : EM ℤ/2 n) (y : EM ℤ/2 2) →
        subst (EM ℤ/2) p (cup x y) ≡ mul 2 n y x
      shift p x y = cong (λ q → subst (EM ℤ/2) q (cup x y))
        (isSetℕ _ _ p (+'≡+ n 2 ∙ +-comm n 2))
        ∙ substComposite (EM ℤ/2) (+'≡+ n 2) (+-comm n 2) (cup x y)
        ∙ cong (subst (EM ℤ/2) (+-comm n 2)) (sym (mul-source n 2 x y))
        ∙ fromPathP (mul-comm n 2 x y)
  step = G.⌣-hom Tm.c-id (2 + n) t
  abstract

    ker : (x : H n) → isInKer step x → x ≡ 0ₕ n
    ker x z = T.rec (squash₂ _ _) (λ { (v , p) → sym p
      ∙ G.Im-mapᵣ⊂Ker-mapₗ Tm.c-id (suc n) t v (onto (suc n) v) })
      (G.Ker-⌣⊂Im-mapₗ Tm.c-id (suc n) t x z)
    on-map : (f : X → EM ℤ/2 n) → fst step ∣ f ∣₂ ≡
      ∣ (λ x → mul 2 n (representative x) (f x)) ∣₂
    on-map f = fromPathP {A = λ i → H (p i)} (λ i → ∣ (λ x → subst-filler (EM ℤ/2) p (cup (f x) (representative x)) i) ∣₂)
      ∙ cong ∣_∣₂ (funExt λ x → shift p (f x) (representative x))
      where
      p : (n +' 2) ≡ 2 + n
      p = G.minusPath Tm.c-id (2 + n) t

  d = 2 + n
  module V = AbGroupStr (snd (coHomGr d ℤ/2 X))

  abstract
    restriction : (x : H d) →
      fst (G.mapᵣ Tm.c-id d) x ≡ fst (G.mapᵣ Tm.c-id d) (pull d (fst-coord d x))
    restriction = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
      cong ∣_∣₂ (funExt λ z → cong f (sym (cong fst (retract z))))

    clear : (x : H d) → isInKer (G.mapᵣ Tm.c-id d) (x V.+ pull d (fst-coord d x))
    clear x = pres· (snd (G.mapᵣ Tm.c-id d)) x (pull d (fst-coord d x))
      ∙ cong (U._+_ d (fst (G.mapᵣ Tm.c-id d) x)) (sym (restriction x))
      ∙ twice (fst (G.mapᵣ Tm.c-id d) x)
      where
      twice : (v : coHom d ℤ/2 G.E) → U._+_ d v v ≡ 0ₕ d
      twice = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
        cong ∣_∣₂ (funExt λ y → +ₖ≡id-ℤ/2 d (f y))

    split : (x : H d) → Σ[ y ∈ H n ] x ≡ (fst step y V.+ pull d (fst-coord d x))
    split x = fst w , sym (cong (V._+ z) (snd w)
      ∙ sym (V.+Assoc x z z) ∙ cong (x V.+_) (dbl z) ∙ V.+IdR x)
      where
      dbl : (v : H d) → (v V.+ v) ≡ 0ₕ d
      dbl = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ∣_∣₂ (funExt λ y → +ₖ≡id-ℤ/2 d (f y))
      z : H d
      z = pull d (fst-coord d x)
      w : Σ[ y ∈ H n ] fst step y ≡ (x V.+ z)
      w = T.rec (λ { (a , p) (b , q) → Σ≡Prop (λ _ → squash₂ _ _)
        (isInjective→isMono step ker (p ∙ sym q)) }) (λ u → u)
        (G.Ker-mapᵣ⊂Im--⌣ Tm.c-id d t (x V.+ z) (clear x))
