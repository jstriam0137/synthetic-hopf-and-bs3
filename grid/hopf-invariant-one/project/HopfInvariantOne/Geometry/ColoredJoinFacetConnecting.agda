{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinFacetConnecting where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum.Base using () renaming (inl to real; inr to extra)
import Cubical.Data.FinData.Base as F
open import Cubical.HITs.Pushout.Base using (cofib∙; inl; inr; push)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; EM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_; rUnitₖ; lUnitₖ)
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (+ₖ≡id-ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; coHomRed; 0ₕ∙)
open import HopfInvariantOne.Geometry.ColoredJoinAttachingMaps using (into; pair; boundary)
open import HopfInvariantOne.Geometry.ColoredJoinCells using (Disk; plus)
open import HopfInvariantOne.Geometry.ColoredJoinCochain using (Loops)
import HopfInvariantOne.Geometry.ColoredJoinSimplexOrientation as O
import HopfInvariantOne.Geometry.ColoredJoinCochainIncidence as I
import HopfInvariantOne.Geometry.ColoredJoinOrientationRigidity as R
open import HopfInvariantOne.Geometry.ColoredJoinTotalBoundary using (disk-arrow)
import HopfInvariantOne.Geometry.ColoredJoinFacetInput as Input
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES

module At (U : Type₀) (s t : ℕ) (h : U → typ (Loops s (EM∙ ℤ/2 (s + t)))) where
  private
    d = s + t
    Z = EM∙ ℤ/2 d
  arrow : plus (U × boundary (pair (suc s))) →∙ plus (U × Disk (suc s))
  arrow = disk-arrow U s
  module L = LES.Sequence arrow ℤ/2 d

  entry : F.Fin (suc (suc s)) → plus (U × boundary (pair (suc s))) →∙ Z
  entry = Input.entry U s Z h

  connected : F.Fin (suc (suc s)) → coHomRed (suc d) ℤ/2 (cofib∙ (arrow .fst))
  connected i = L.connecting .fst ST.∣ entry i ∣₂

private
  module Edge (U : Type₀) (t : ℕ) (h : U → EM ℤ/2 t) where
    open At U 0 t h
    left right : F.Fin 2
    left = F.zero
    right = F.suc F.zero
    module Source = AbGroupStr (coHomRedGr t ℤ/2 (plus (U × boundary (pair 1))) .snd)
    module Dest = AbGroupStr (coHomRedGr (suc t) ℤ/2 (cofib∙ (arrow .fst)) .snd)
    extension : plus (U × Disk 1) →∙ EM∙ ℤ/2 t
    extension .fst (real (u , _)) = h u
    extension .fst (extra tt) = pt (EM∙ ℤ/2 t)
    extension .snd = refl
    -- On the two actual edge endpoints the values are (h,0) and (0,h).
    -- Their sum is the restriction of the constant-in-the-disk extension.
    extends : (ST.∣ entry left ∣₂ Source.+ ST.∣ entry right ∣₂) ≡ L.E.restriction .fst ST.∣ extension ∣₂
    extends = cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM t) (funExt β))
      where
      β : (a : typ (plus (U × boundary (pair 1)))) →
        entry left .fst a +ₖ entry right .fst a ≡ extension .fst (arrow .fst a)
      β (extra tt) = rUnitₖ t _
      β (real (u , inl tt)) = rUnitₖ t (h u)
      β (real (u , inr (inl ())))
      β (real (u , inr (inr tt))) = lUnitₖ t (h u)
      β (real (u , inr (push () j)))
      β (real (u , push () j))
    adds : (connected left Dest.+ connected right) ≡ Dest.0g
    adds = sym (IsGroupHom.pres· (L.connecting .snd) ST.∣ entry left ∣₂ ST.∣ entry right ∣₂)
      ∙ cong (L.connecting .fst) extends ∙ L.connecting-restriction-zero ST.∣ extension ∣₂
    twice : (y : coHomRed (suc t) ℤ/2 (cofib∙ (arrow .fst))) → y Dest.+ y ≡ Dest.0g
    twice = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂
      (→∙Homogeneous≡ (isHomogeneousEM (suc t)) (funExt λ a → +ₖ≡id-ℤ/2 (suc t) (f .fst a)))
    equal : connected left ≡ connected right
    equal = sym (Dest.+IdR (connected left)) ∙ cong (connected left Dest.+_) (sym (twice (connected right)))
      ∙ Dest.+Assoc (connected left) (connected right) (connected right) ∙ cong (Dest._+ connected right) adds ∙ Dest.+IdL (connected right)

open At using (connected)
abstract
  same : (U : Type₀) (s t : ℕ) (h : U → typ (Loops s (EM∙ ℤ/2 (s + t))))
    (i j : F.Fin (suc (suc s))) → connected U s t h i ≡ connected U s t h j
  same U zero t h F.zero F.zero = refl
  same U zero t h F.zero (F.suc F.zero) = Edge.equal U t h
  same U zero t h (F.suc F.zero) F.zero = sym (Edge.equal U t h)
  same U zero t h (F.suc F.zero) (F.suc F.zero) = refl
  same U (suc s) t h i j = cong (λ f → A.L.connecting .fst ST.∣ f ∣₂)
    (→∙Homogeneous≡ (isHomogeneousEM ((suc s) + t)) (funExt λ where
      (real (u , b)) → R.Positive.facets-agree s t i j (h u) b
      (extra tt) → refl))
    where module A = At U (suc s) t h
