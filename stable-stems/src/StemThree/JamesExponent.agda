{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemThree.JamesExponent where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Nat using (ℕ; _·_)
open import Cubical.Data.Int using (pos; pos·pos)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; distrℤ·; ℤ·≡·; rUnitℤ·)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (botᵣIso)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import HopfLiftDesuspension using (lift-through-Hopf)
open import StemThree.SmallSphereBounds using (five-three-choice)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
import MetastableEtaClassification as Eta
import JamesRimPrimaryLift as J
import JamesRimFiniteStage as Fin
import RelativeBottomCollapse as B
import RelativeMeasuredCorrection as M
import ThirdJamesCorrection as James
import JamesQuadraticCollapse as Calibration

Exponent : ℕ → Group₀ → Type₀
Exponent n G = (x : fst G) → pos n ℤ[ G ]· x ≡ GroupStr.1g (snd G)

private
  flatten : (G : Group₀) (m n : ℕ) (x : fst G) →
    pos (m · n) ℤ[ G ]· x ≡ pos m ℤ[ G ]· (pos n ℤ[ G ]· x)
  flatten G m n x = cong (_ℤ[ G ]· x) (pos·pos m n ∙ ℤ·≡· (pos m) (pos n))
    ∙ homPresℤ· ((λ z → z ℤ[ G ]· x) , makeIsGroupHom (distrℤ· G x)) (pos n) (pos m)

  transfer : {G H : Group₀} (h : GroupHom G H) (n : ℕ) (x : fst G)
    → pos n ℤ[ G ]· x ≡ GroupStr.1g (snd G)
    → pos n ℤ[ H ]· fst h x ≡ GroupStr.1g (snd H)
  transfer h n x p = sym (homPresℤ· h x (pos n)) ∙ cong (fst h) p ∙ IsGroupHom.pres1 (snd h)

  G₃ = π'Gr 4 (S₊∙ 3)
  module S = GroupStr (snd G₃)
  a = ST.∣ Eta.η₃η₄ ∣₂

  twice-a : a S.· a ≡ S.1g
  twice-a = PT.rec (S.is-set _ _)
    (λ { (inl p) → p ; (inr p) → p ∙ GroupTheory.·CancelL G₃ a (p ∙ sym (S.·IdR a)) })
    (five-three-choice (a S.· a))

  five-three : Exponent 2 G₃
  five-three x = PT.rec (S.is-set _ _)
    (λ { (inl p) → cong (pos 2 ℤ[ G₃ ]·_) p ∙ rUnitℤ· G₃ (pos 2)
       ; (inr p) → cong (pos 2 ℤ[ G₃ ]·_) p ∙ cong (a S.·_) (S.·IdR a) ∙ twice-a })
    (five-three-choice x)

  five-two : Exponent 2 (π'Gr 4 (S₊∙ 2))
  five-two = ST.elim (λ x → isProp→isSet (ST.squash₂ _ _)) λ f →
    subst (λ u → pos 2 ℤ[ π'Gr 4 (S₊∙ 2) ]· u ≡ 1π' 5)
      (cong ST.∣_∣₂ (snd (lift-through-Hopf f)))
      (transfer (π'∘∙Hom 4 HopfMap) 2 ST.∣ fst (lift-through-Hopf f) ∣₂
        (five-three ST.∣ fst (lift-through-Hopf f) ∣₂))

-- A degree-three correction and a double lift multiply the bottom exponent by six.
module FromBottom (m : ℕ) (kills-bottom : Exponent m (π'Gr 4 (S₊∙ 2))) where
  private
    module Read = J.J₂.LoopComparison 2 (sphereConnected 2) (isConnectedSubtr 2 1 (sphereConnected 2))
    L = π'Gr 4 (Ω (S₊∙ 3))
    module Ls = GroupStr (snd L)
    module R = GroupStr (snd M.G)
    module C = GroupStr (snd M.U)
    read = π'∘∙Hom 4 J.realize
    bottom = B.B.A→B 4
    word = π'∘∙Hom 4 J.read-word

    -- Subtract a class killed in the third James stage whose coordinate
    -- agrees with that of 3v. The difference comes from the bottom sphere.
    relative-exponent : (v : fst M.G) → pos (m · 3) ℤ[ L ]· fst read v ≡ Ls.1g
    relative-exponent v = PT.rec (Ls.is-set _ _) correct
      (James.calibrated-correction Calibration.collapse-calibration v)
      where
      t = pos 3 ℤ[ M.G ]· v
      correct : (Σ[ k ∈ fst M.G ] (fst M.erase k ≡ 1π' 5)
        × (fst M.axis k ≡ pos 3 ℤ[ M.U ]· fst M.axis v)) →
        pos (m · 3) ℤ[ L ]· fst read v ≡ Ls.1g
      correct (k , null , coordinate) =
        PT.rec (Ls.is-set _ _) (λ { (b , over) →
          flatten L m 3 (fst read v) ∙ cong (pos m ℤ[ L ]·_)
            (sym (homPresℤ· read v (pos 3)) ∙ sym read-equal ∙ cong (fst read) (sym over))
            ∙ transfer (compGroupHom bottom read) m b (kills-bottom b) })
          (B.zero→bottom delta axis-zero)
        where
        delta = t R.· R.inv k
        axis-zero : fst M.axis delta ≡ C.1g
        axis-zero = IsGroupHom.pres· (snd M.axis) t _
          ∙ cong₂ C._·_ (homPresℤ· M.axis v (pos 3) ∙ sym coordinate)
            (IsGroupHom.presinv (snd M.axis) k) ∙ C.·InvR _
        read-equal : fst read delta ≡ fst read t
        read-equal = IsGroupHom.pres· (snd read) t _
          ∙ cong (fst read t Ls.·_) (IsGroupHom.presinv (snd read) k
            ∙ cong Ls.inv (Fin.three-zero→real-zero k null) ∙ GroupTheory.inv1g L)
          ∙ Ls.·IdR _

    triangle : (v : fst M.G) → fst read v ≡ fst word (fst (J.Q.fib→A 4) v)
    triangle = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
      cong ST.∣_∣₂ (∘∙-assoc J.read-word (fst , refl) f)

    stage-exponent : (s : π' 5 J.stage) → pos ((m · 3) · 2) ℤ[ L ]· fst word s ≡ Ls.1g
    stage-exponent s = PT.rec (Ls.is-set _ _) (λ { (v , p) →
      flatten L (m · 3) 2 (fst word s)
      ∙ cong (pos (m · 3) ℤ[ L ]·_) (cong (fst word s Ls.·_) (Ls.·IdR _)
        ∙ sym (IsGroupHom.pres· (snd word) s s)
        ∙ cong (fst word) (sym p) ∙ sym (triangle v))
      ∙ relative-exponent v }) (J.stage-double-lift s)

    loop-exponent : Exponent ((m · 3) · 2) L
    loop-exponent x = PT.rec (Ls.is-set _ _) (λ { (s , p) →
      cong (pos ((m · 3) · 2) ℤ[ L ]·_) (sym p) ∙ stage-exponent s })
      (post-surjective 4 J.read-word Read.cell→Ω-connected x)

  six-three-exponent : Exponent ((m · 3) · 2) (π'Gr 5 (S₊∙ 3))
  six-three-exponent x = sym (Iso.sec iso _) ∙ cong (Iso.fun iso)
    (homPresℤ· J.adjoint x (pos ((m · 3) · 2)) ∙ loop-exponent (fst J.adjoint x)
      ∙ sym (IsGroupHom.pres1 (snd J.adjoint))) ∙ Iso.sec iso _
    where iso = ST.setTruncIso (botᵣIso {A = S₊∙ 2} 5)

six-three-exponent : Exponent 12 (π'Gr 5 (S₊∙ 3))
six-three-exponent = FromBottom.six-three-exponent 2 five-two
