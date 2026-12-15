{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MuClassification where

-- The two James calculations together settle the extension. All the
-- results apply to every representative produced by the construction.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.CircleExponents using (Exponent)
open import NineJamesFour public using (C₂; K)
open import NineJamesCases public using (SplitCharts; module Charts)
open import LowMooreMu public using (Candidate; exists; module Candidate)
open import LowMooreSplit public using (Marked; Basis)
import NinthStem as N
import LowMooreSplit as Split
import JamesTest
import MuValue

abstract
  james-value : (h : JamesTest.James) (p : JamesTest.Agreement h) (c : Candidate) →
    fst (N.James.H h p) S.∣ Candidate.μ₃ c ∣₂ ≡ N.target
  james-value = MuValue.On.value

  with-representative : (c : Candidate) → Marked c
  with-representative = Split.On.marked

  marked : T.∥ Σ[ c ∈ Candidate ] Marked c ∥₁
  marked = T.map (λ c → c , with-representative c) exists

  simultaneous : T.∥ SplitCharts ∥₁
  simultaneous = T.map (λ c → fst (with-representative c)) exists

  indivisible : N.Indivisible
  indivisible = N.indivisible simultaneous

  twelve-three : T.∥ GroupEquiv K (π'Gr 11 (S₊∙ 3)) ∥₁
  twelve-three = T.map Charts.twelve-three simultaneous

  twelve-two : T.∥ GroupEquiv K (π'Gr 11 (S₊∙ 2)) ∥₁
  twelve-two = T.map Charts.twelve-two simultaneous

  thirteen-four : T.∥ GroupEquiv (DirProd C₂ K) (π'Gr 12 (S₊∙ 4)) ∥₁
  thirteen-four = T.map Charts.thirteen-four simultaneous

module Five where
  open N.Five public using (A₄; A₅; E₄; onto; bound)
  open IsGroupHom
  private
    P = DirProd C₂ K
    abstract
      two : Exponent 2 C₂
      two = ℤ/2-elim {A = λ i → pos 2 ℤ[ C₂ ]· i ≡ GroupStr.1g (snd C₂)} refl refl

      binary : Exponent 2 P
      binary (x , y , z) = ≡-× (two x) (≡-× (two y) (two z))

      transfer : GroupEquiv P A₄ → Exponent 2 A₄
      transfer e x = cong (pos 2 ℤ[ A₄ ]·_) (sym (secEq (fst e) x))
        ∙ sym (homPresℤ· (GroupEquiv→GroupHom e) (invEq (fst e) x) (pos 2))
        ∙ cong (fst (fst e)) (binary (invEq (fst e) x)) ∙ pres1 (snd e)

  abstract
    source : Exponent 2 A₄
    source = T.rec (isPropΠ λ _ → S.squash₂ _ _) transfer thirteen-four

    exponent : Exponent 2 A₅
    exponent x = T.rec (S.squash₂ _ _) (λ { (v , p) →
      cong (pos 2 ℤ[ A₅ ]·_) (sym p) ∙ sym (homPresℤ· E₄ v (pos 2))
        ∙ cong (fst E₄) (source v) ∙ pres1 (snd E₄) }) (onto x)
