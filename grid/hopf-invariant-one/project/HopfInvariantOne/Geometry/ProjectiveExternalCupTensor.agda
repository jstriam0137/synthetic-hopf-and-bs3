{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ProjectiveExternalCupTensor where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Data.Nat using (ℕ; suc; _+_; isSetℕ; module PlusBis)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomFun; 0ₕ)
import Cubical.HITs.SetTruncation as ST
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
import HopfInvariantOne.Algebra.MilnorProjectiveScalars as RP
import HopfInvariantOne.Geometry.ProjectiveCupBasisRepresentatives as B
import HopfInvariantOne.Geometry.ProjectiveExternalCupKunneth as K
import HopfInvariantOne.Geometry.FiniteExternalCupKunnethAxis as Axis
import HopfInvariantOne.SteenrodSource.CohomologyCartan as Cartan
open PlusBis

module At (A : Type₀) where
  X = A × RP.X
  module C = Cartan.Construction X
  H = C.H

  cross : (p q : ℕ) → coHom p ℤ/2 A → H (p + q)
  cross p q h = C.cupH⁺ p q (coHomFun p fst h) (coHomFun q snd (RP.gen q))

  module In (d : ℕ) where
    module T = K.At d
    module J = T.J
    module O = T.Over A
    module E = Axis.At RP.X ℤ/2Ring d (suc d) J.p J.q J.degree (λ i → B.rep (J.q i)) A

    agrees : (i : J.Labels) (degree : J.p i + J.q i ≡ d) (h : coHom (J.p i) ℤ/2 A)
      → subst H degree (cross (J.p i) (J.q i) h) ≡ E.basic i h
    agrees i degree = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
      cong (subst H degree) (C.cupH⁺-source p q (coHomFun p fst ST.∣ f ∣₂) (coHomFun q snd (RP.gen q)))
      ∙ sym (substComposite H (+'≡+ p q) degree _)
      ∙ cong₂ (subst H) (isSetℕ _ _ _ (J.degree i))
        (cong (λ h → Cup._⌣_ {G'' = ℤ/2Ring} {n = p} {m = q} (coHomFun p fst ST.∣ f ∣₂) (coHomFun q snd h)) (sym (B.represents q)))
      ∙ C.transport-representative (J.degree i) _
      where
      p = J.p i
      q = J.q i

    selected : (i : J.Labels) (degree : J.p i + J.q i ≡ d) (h : coHom (J.p i) ℤ/2 A)
      → O.coefficient i .fst (subst H degree (cross (J.p i) (J.q i) h)) ≡ h
    selected i degree h = cong (O.coefficient i .fst) (agrees i degree h)
      ∙ funExt⁻ (E.reads T.mapping i h) i ∙ E.on i h

    missing : (i j : J.Labels) → (i ≡ j → ⊥) → (degree : J.p i + J.q i ≡ d) (h : coHom (J.p i) ℤ/2 A)
      → O.coefficient j .fst (subst H degree (cross (J.p i) (J.q i) h)) ≡ 0ₕ (J.p j)
    missing i j ne degree h = cong (O.coefficient j .fst) (agrees i degree h)
      ∙ funExt⁻ (E.reads T.mapping i h) j ∙ E.off i j ne h
