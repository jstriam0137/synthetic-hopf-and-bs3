{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FiveCoextension where

-- A representative of the marked sixth stem lifts through the top
-- collapse on J₂(S⁴). Consequently any compatible map on J₃(S⁴)
-- hits every class of π₁₄(ΩS⁹).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; botᵣIso; bot□; hom-botᵣ)
open import Cubical.Algebra.Group.Morphisms using (GroupIso; isSurjective; isInIm)
open import Cubical.Algebra.Group.MorphismProperties
  using (compGroupEquiv; invGroupIso; GroupIso→GroupEquiv; makeIsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import MarkedSixth using (ν²; sixth-stem; sixth-stem-at-one)
open import CayleyDicksonPointedProjection using (projection-pointed)
import StemSeven.JamesReading as J
import StemSeven.JamesFiniteNull as N
import StemSeven.JamesFinite as Fin
import StemSeven.Cyclic120 as Cyclic
import FiveCoextensionCell as Cell
import FiveCoextensionNu as Nu

private
  module Q = Nu.For (fst (suspMap 6 projection-pointed))

abstract
  marked-lift : PT.∥ Σ[ u ∈ (S₊∙ 14 →∙ J.stage) ] J.collapse ∘∙ u ≡ ν² ∥₁
  marked-lift = PT.map (λ { (u , r) → u , r ∙ Q.marked }) (Cell.Along.coextend Q.a Q.null)

private
  X = S₊∙ 8
  Z = Ω (S₊∙ 9)
  σ = toSuspPointed X
  G = π'Gr 13 Fin.three
  H = π'Gr 13 Z
  adj : GroupIso H (π'Gr 14 (S₊∙ 9))
  fst adj = ST.setTruncIso (botᵣIso {A = X} 14)
  snd adj = makeIsGroupHom (ST.elim2 (λ _ _ → ST.isSetPathImplicit)
    λ f g → cong ST.∣_∣₂ (hom-botᵣ {A = X} 13 f g))

  chart = compGroupEquiv (sixth-stem 1) (GroupIso→GroupEquiv (invGroupIso adj))
  module Target = Cyclic.Chart 1 H chart

  abstract
    generator : Target.generator ≡ ST.∣ σ ∘∙ ν² ∣₂
    generator = cong (Iso.inv (fst adj))
      (sixth-stem-at-one 1 ∙ cong ST.∣_∣₂ (bot□ 13 ν²)) ∙ Iso.ret (fst adj) ST.∣ σ ∘∙ ν² ∣₂

module On (h : Fin.three →∙ Z) (p : h ∘∙ N.include ≡ σ ∘∙ J.collapse) where
  private
    read = π'∘∙Hom 13 h

    abstract
      hit : isInIm read Target.generator
      hit = PT.map (λ { (u , r) → ST.∣ N.include ∘∙ u ∣₂ ,
        cong ST.∣_∣₂ (sym (∘∙-assoc h N.include u) ∙ cong (_∘∙ u) p
          ∙ ∘∙-assoc σ J.collapse u ∙ cong (σ ∘∙_) r) ∙ sym generator }) marked-lift

  abstract
    onto : isSurjective (π'∘∙Hom 13 h)
    onto y = PT.map (λ { (u , r) → k ℤ[ G ]· u ,
      homPresℤ· read u k ∙ cong (k ℤ[ H ]·_) r ∙ Target.generates y }) hit
      where
      k : Cubical.Data.Int.Base.ℤ
      k = pos (fst (invEq (fst chart) y))
