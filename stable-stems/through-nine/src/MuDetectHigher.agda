{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MuDetectHigher where

-- Detect the composite on π₁₁ using only J₂(S⁴) and the existing
-- length-three collapse test. No global, chosen James map in degree
-- five is needed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Relation.Nullary using (¬_)
open import HopfStable.Connectivity using (connected-pi'-contractible)
open import HopfInvariantOne.Geometry.CofiberRotation using (module Rotation)
open import StemSeven.JamesLiftable using (read-zero→collapse-zero)
import StemSeven.JamesReading as J
open import MuDetect using (module M)
open import MuDetectBottom using (bottom; test; L; read)
import MuDetectDegree as D
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)

private
  module R = Rotation M.degree
  module T = M.Into (S₊∙ 8)

  abstract
    cancel : R.inverse-map ∘∙ M.top ≡ R.Q.quotient
    cancel = ΣPathP (funExt over , sym (lUnit (snd R.Q.quotient)))
      where
      over : (x : typ M.M) → fst R.inverse-map (fst M.top x) ≡ fst R.Q.quotient x
      over (inl tt) = refl
      over (inr b) = push b
      over (push a i) = R.from-to (inr (push a i))

    factor : (h : M.M →∙ S₊∙ 8) →
      PT.∥ Σ[ f ∈ (S₊∙ 8 →∙ S₊∙ 8) ] f ∘∙ M.top ≡ h ∥₁
    factor h = PT.map via (Iso.fun ST.PathIdTrunc₀Iso
      (isContr→isProp (connected-pi'-contractible {A = S₊∙ 8} 6 (sphereConnected 8))
        ∣ h ∘∙ M.bottom ∣₂ (1π' 7)))
      where
      via : (p : h ∘∙ M.bottom ≡ const∙ _ _) →
        Σ[ f ∈ (S₊∙ 8 →∙ S₊∙ 8) ] f ∘∙ M.top ≡ h
      via p = ext ∘∙ R.inverse-map , ∘∙-assoc ext R.inverse-map M.top
        ∙ cong (ext ∘∙_) cancel ∙ R.Q.specified-extension-codomain h p
        where
        ext : R.Q.Cofiber →∙ S₊∙ 8
        ext = R.Q.specified-extension h p

module On (e : GroupEquiv (ℤGroup/ 24) D.Y) (w : S₊∙ 11 →∙ M.M) (v : S₊∙ 10 →∙ S₊∙ 7)
  (eq : ∣ M.top ∘∙ w ∣₂ ≡ ∣ suspMap 9 v ∣₂) (order : ∣ suspMap 9 v ∣₂ ≡ D.With.mark e) where
  open D.With e using (divide)

  abstract
    detects : (h : M.M →∙ S₊∙ 8) → ∣ h ∘∙ w ∣₂ ≡ 1π' 11 → ∣ h ∣₂ ≡ ∣ const∙ _ _ ∣₂
    detects h p = PT.rec (ST.squash₂ _ _) (λ { (f , r) → sym (cong ∣_∣₂ r)
      ∙ T.killed ∣ f ∣₂ PT.∣ divide f v order
        (cong (ST.map (f ∘∙_)) (sym eq)
          ∙ cong ∣_∣₂ (sym (∘∙-assoc f M.top w) ∙ cong (_∘∙ w) r) ∙ p) ∣₁ }) (factor h)

    test-zero : (u : M.M →∙ J.stage) →
      ∣ J.read-word ∘∙ (u ∘∙ w) ∣₂ ≡ 1π' 11 → test u
    test-zero u p = detects (J.collapse ∘∙ u)
      (cong ∣_∣₂ (∘∙-assoc J.collapse u w) ∙ read-zero→collapse-zero ∣ u ∘∙ w ∣₂ p)

    nonzero : (u : M.M →∙ J.stage) →
      ¬ (pos 4 ℤ[ L ]· fst read ∣ u ∘∙ M.bottom ∣₂ ≡ 1π' 7)
      → ¬ (∣ J.read-word ∘∙ (u ∘∙ w) ∣₂ ≡ 1π' 11)
    nonzero u nz p = nz (bottom u (test-zero u p))
