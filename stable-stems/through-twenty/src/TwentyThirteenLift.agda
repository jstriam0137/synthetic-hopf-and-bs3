{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyThirteenLift where

-- The parity of the critical James invariant is detected by W₁₃.
-- Over the Moore extension of 120σ₂₄ it therefore vanishes,
-- giving a lift of W₁₄·120σ₂₇ killed by two.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; botᵣ)
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import ThreeByThree using (Period)
open import TwentyRimTransfer using (A; E₁₃; P₁₄; module Thirteen)
open import TwentyThirteenInput public using (axis)
open import TwentyThirteenInput using (module I; c; up; rises; off; order)
import TwelfthUpperCharts
import TwelfthStable
import HopfKernel.Brunerie as W
import JamesInvariant
import StemSeven.EtaPre as Pre
open ST using (∣_∣₂)

private
  module J = JamesInvariant.James 11 23 (11 , refl) (10 , refl)
    using (module M; module R; H; P; V; Y; killed; post; read-equiv; value; δ)

  module P = TwelfthUpperCharts.At TwelfthStable.nonzero using (thirteen; thirteen-one)
  module Q = W.Critical 12 using (square)
  abstract
    mark : fst J.P I.B.one ≡ fst (fst P.thirteen) (1 , tt)
    mark = cong ∣_∣₂ (∘∙-idˡ (W.Critical.w 11)) ∙ sym P.thirteen-one

  module B = I.Over {X = J.M.X} {Y = J.M.stage} J.M.bottom J.M.rim {L = π'Gr 24 J.M.X} J.P P.thirteen mark
  abstract
    origin : (y : fst J.Y) → Σ[ v ∈ fst J.V ] fst J.R.realize v ≡ y
    origin y = invEq (fst J.read-equiv) y , secEq (fst J.read-equiv) y

    agree : (v : fst J.V) → fst J.δ v ≡ B.connect v
    agree = ST.elim (λ _ → ST.isSetPathImplicit) λ _ → refl

    trace : (v : fst J.V) → fst J.post (fst J.H (fst (fst J.read-equiv) v)) ≡ B.connect v
    trace v = J.value v ∙ agree v

    realizes : (g : B.Pair) (v : fst J.V) →
      fst Thirteen.R.realize (B.pre g v) ≡
      ST.map (_∘∙ suspMap 32 (suspMap 31 (suspMap 30 g))) (fst J.R.realize v)
    realizes g = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ∣_∣₂
      (ΣPathP (funExt (λ { north → refl ; south → refl ; (merid t i) → refl }) , rUnit refl)
        ∙ cong (botᵣ {A = J.M.X} 26 (J.M.read ∘∙ f) ∘∙_) (Pre.With.to-normal (suspMap 31 (suspMap 30 g))))

    value : (v : fst J.V) → fst J.R.realize v ≡ Q.square →
      (g : B.Pair) → fst up ∣ g ∣₂ ≡ axis → fst Thirteen.R.realize (B.pre g v) ≡ fst P₁₄ axis
    value v q g t = realizes g v ∙ cong (ST.map (_∘∙ suspMap 32 (suspMap 31 (suspMap 30 g)))) q
      ∙ cong (fst P₁₄) t

    through : (v : fst J.V) → fst J.R.realize v ≡ Q.square →
      (u : fst I.U) → Period 2 I.U u → I.Off u → fst up u ≡ axis →
      T.∥ Σ[ z ∈ fst (A 13) ] Period 2 (A 13) z × (fst E₁₃ z ≡ fst P₁₄ axis) ∥₁
    through v q u ord dead high = T.rec T.squash₁ (λ { (g , t , r) → T.map (λ { (z , p , e) → z , p ,
        sym (Thirteen.R.realize-bottom z) ∙ cong (fst Thirteen.R.realize) e ∙ value v q g (cong (fst up) t ∙ high) }) r })
      (B.Given.lift v (fst J.H (fst (fst J.read-equiv) v)) (J.killed (fst (fst J.read-equiv) v))
        (trace v) u ord dead)

abstract
  exists : T.∥ Σ[ z ∈ fst (A 13) ] Period 2 (A 13) z × (fst E₁₃ z ≡ fst P₁₄ axis) ∥₁
  exists = through (fst (origin Q.square)) (snd (origin Q.square)) c order off rises
