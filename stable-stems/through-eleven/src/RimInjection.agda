{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimInjection where

-- The second James stage on S⁴ retains the suspended three-torsion
-- of π₁₃(S³). A doubled relation comes from the Whitehead square.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int using (pos; abs)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected using (isConnectedFunSubtr)
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (eight)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.CircleExponents using (Exponent)
open import QuaternionicImage using (B; D; G; E₃)
open import RimSphere using (Q; module M)
open import RimWhitehead using (post)
open import QuaternionicDegree using (degree-two)
import QuaternionicAxes as Axis
import QuaternionicRim as Lift
import RimAxis
import FibreConeExcision as Excision
import OddFourthReduction
open OddFourthReduction.Coordinates using (top; bottom; tail)
import StemSeven.JamesReading as J

b : S₊∙ 4 →∙ J.stage
b = P.inr , refl
enter = π'∘∙Hom 13 b

private
  open IsGroupHom
  module A = GroupStr (snd G)
  module H = GroupStr (snd D)
  K = π'Gr 13 M.Q.fib
  p = M.Q.fib→A 13
  i = M.Q.A→B 13
  module E = Excision.Attachment 13 7 8 refl (sphereConnected 7) M.rim
    (isConnectedFunSubtr 9 1 _ M.rim-connected)

  module At (v : Lift.Lift) where
    module V = Lift.At v
    module Bound = RimAxis.Model (fst V.σ)
      (λ r → snotz (sym (degree-two v) ∙ cong abs r))
      V.map V.map-connected Axis.y-connected

  abstract
    exponent : Exponent 2 (π'Gr 13 Q)
    exponent x = T.rec (ST.squash₂ _ _) (λ v → At.Bound.bound v x) Lift.exists

    doubled : (x : fst G) → isInKer i x → isInIm post (pos 2 ℤ[ G ]· x)
    doubled x h = T.rec T.squash₁ (λ { (v , t) → T.map
      (λ { (u , r) → u , sym (RimWhitehead.compare u)
        ∙ cong (fst p) r ∙ homPresℤ· p v (pos 2) ∙ cong (pos 2 ℤ[ G ]·_) t })
      (E.kernel _ (homPresℤ· (π'∘∙Hom 13 E.j) v (pos 2) ∙ exponent _)) })
      (M.Q.Ker-A→B⊂Im-fib→A 13 x h)

    to-apex : (x : fst G) → isInKer enter x → isInKer i x
    to-apex x h = via x ∙ cong (fst change) h ∙ pres1 (snd change)
      where
      change : Cubical.Algebra.Group.Morphisms.GroupHom (π'Gr 13 J.stage) (π'Gr 13 M.stage)
      change = π'∘∙Hom 13 J.identity
      via : (y : fst G) → fst i y ≡ fst change (fst enter y)
      via = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ST.∣_∣₂
        (cong (_∘∙ u) (ΣPathP (refl , lUnit (snd M.bottom)))
          ∙ ∘∙-assoc J.identity b u)

abstract
  kernel : (x : fst G) → isInKer top x → isInKer enter x → pos 8 ℤ[ G ]· x ≡ A.1g
  kernel x t h = T.rec (ST.squash₂ _ _) (λ { (u , r) →
    multiply G x 4 2 ∙ cong (pos 4 ℤ[ G ]·_) (sym r)
      ∙ sym (homPresℤ· post u (pos 4))
      ∙ cong (fst post) (RimWhitehead.kernel u
        (cong (fst top) r ∙ homPresℤ· top x (pos 2) ∙ cong (pos 2 ℤ[ B ]·_) t
          ∙ Cubical.Algebra.Group.ZAction.rUnitℤ· B (pos 2))) ∙ pres1 (snd post) })
    (doubled x (to-apex x h))

  injective : (x : fst D) → pos 3 ℤ[ D ]· x ≡ H.1g → isInKer enter (fst E₃ x) → x ≡ H.1g
  injective x t h = sym (cong snd (tail x)) ∙ cong (fst bottom)
    (sym (snd (eight 1) G (fst E₃ x)
      (sym (homPresℤ· E₃ x (pos 3)) ∙ cong (fst E₃) t ∙ pres1 (snd E₃)))
      ∙ cong (pos (fst (eight 1)) ℤ[ G ]·_) (kernel (fst E₃ x) (cong fst (tail x)) h)
      ∙ Cubical.Algebra.Group.ZAction.rUnitℤ· G (pos (fst (eight 1)))) ∙ pres1 (snd bottom)
