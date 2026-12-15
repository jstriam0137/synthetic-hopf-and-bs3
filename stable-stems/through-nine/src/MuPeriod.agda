{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MuPeriod where

-- Double a representative of ⟨η,2,8σ₂⟩ by postcomposition and shuffle
-- to ⟨2,η,2⟩ ∘ Σ(8σ₂). The latter vanishes for every choice because the
-- second stem has exponent two and the final factor is even.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected using (isConnectedSubtr; isConnectedSuc→isSurjection)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom; isConnectedSuspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableSecond using (second-stem)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import HigherStems.ScalarComposition using (degree; pinchMultiple-class; target-degree)
open import HigherStems.Ninth using (Candidate; left; middle; right; right-base; module Bracket)
import HigherStems.HopfPrimary as Hopf
import HigherStems.EtaPrimary as Eta
import HigherStems.TodaCofiber as Cof
import StemSeven.EtaPre as Pre
import NineSpectrumShuffle as Shuffle

private
  twice = degree 10 2
  module J = Shuffle.At twice left middle right
  module F = Cof.For left middle right
  Z = π'Gr 19 (S₊∙ 11)
  X = π'Gr 12 (S₊∙ 11)

module Triple = J.R

-- Compare the meridian and cofiber presentations, preserving both nulls.
abstract
  compare : (p : Bracket.LeftNull) (q : Bracket.RightNull) →
    Triple.value p q ≡ Bracket.value (p , q)
  compare p q = cong ∣_∣₂ (cong (Triple.extension p ∘∙_) same ∙ F.factorization p q)
    where
    same : Triple.coextension q ≡ F.coextension q
    same = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , refl)

  member : (c : Candidate) → Triple.InBracket (fst c)
  member (x , m) = PT.map (λ { ((p , q) , e) → p , q , compare p q ∙ e }) m

private
  abstract
    first-null : PT.∥ J.L.Left ∥₁
    first-null = Iso.fun ST.PathIdTrunc₀Iso (target-degree (Eta.η 7) 2 ∙ Eta.two-η 8)

    -- Every class at the first stable sphere is a suspension.
    scalar : (x : fst Z) → ST.map (twice ∘∙_) x ≡ pos 2 ℤ[ Z ]· x
    scalar = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      PT.rec (ST.squash₂ _ _) (λ { (v , e) →
        cong (λ z → ∣ twice ∘∙ z ∣₂) (sym e) ∙ target-degree v 2
          ∙ cong (λ z → pos 2 ℤ[ Z ]· ∣ z ∣₂) e })
        (isConnectedSuc→isSurjection {n = 0} (isConnectedSuspMap 18 9) u)

  module Zero = GroupTheory Z
  module M = GroupStr (snd Z)
  σ = Hopf.σ₂ 2
  σ₁ = suspMap 17 σ
  σ₂ = suspMap 18 σ₁
  E = suspMapπ'Hom {A = S₊∙ 11} 17
  E' = suspMapπ'Hom {A = S₊∙ 12} 18
  pre = Pre.With.At.by σ₁ (S₊∙ 11)

  abstract
    suspended : ∣ suspMap 18 right ∣₂ ≡ pos 8 ℤ[ π'Gr 19 (S₊∙ 13) ]· ∣ σ₂ ∣₂
    suspended = cong (fst E') (cong (fst E) (sym (pinchMultiple-class 17 8 σ))
      ∙ homPresℤ· E ∣ σ ∣₂ (pos 8)) ∙ homPresℤ· E' ∣ σ₁ ∣₂ (pos 8)

    even : (x : fst X) → pos 8 ℤ[ X ]· x ≡ 1π' 13
    even x = multiply X x 4 2 ∙ cong (pos 4 ℤ[ X ]·_) (Chart.period 1 X (second-stem 7) x)
      ∙ rUnitℤ· X (pos 4)

abstract
  outer : (x : fst X) → ST.map (_∘∙ suspMap 18 right) x ≡ M.1g
  outer = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
    cong (fst (π'∘∙Hom 19 u)) suspended ∙ homPresℤ· (π'∘∙Hom 19 u) ∣ σ₂ ∣₂ (pos 8)
      ∙ sym (homPresℤ· pre ∣ u ∣₂ (pos 8)) ∙ cong (fst pre) (even ∣ u ∣₂)
      ∙ IsGroupHom.pres1 (snd pre)

  two-value : (p : Triple.Left) (q : Triple.Right) → pos 2 ℤ[ Z ]· Triple.value p q ≡ 1π' 20
  two-value p q = sym (scalar (Triple.value p q))
    ∙ PT.rec (ST.squash₂ _ _) (λ r → sym (Zero.invInv _)
      ∙ cong M.inv (sym (J.With.shuffle r p q (isConnectedSubtr 3 9 (sphereConnected 11)))
        ∙ outer (J.L.value r p)) ∙ Zero.inv1g) first-null

  two : (c : Candidate) → pos 2 ℤ[ Z ]· fst c ≡ 1π' 20
  two c = PT.rec (ST.squash₂ _ _) (λ { (p , q , e) →
    cong (pos 2 ℤ[ Z ]·_) (sym e) ∙ two-value p q }) (member c)
