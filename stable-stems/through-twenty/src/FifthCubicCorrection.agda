{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifthCubicCorrection where

-- An order-three obstruction on the second James stage that dies
-- under realization has a product representative. Choose the coefficient
-- from the cubic comparison first, then clear the factors 2 and 5.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as S using (∣_∣₂)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupIso→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import ThreeByThree using (send; Period)
open IsGroupHom
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
open import StemSeven.JamesReading using (module M)
open import StemThree.TwoPrimaryReadout using (multiply)
open import PrimaryHeight using (cancel)
open import RelativeMultiple using (Killed)
open import MultipleLift using (Divides)
open import ThreeByThree using (Reflects)
open import FifthCubicInvariant using (James; Agreement; exists)
open import FifthCubicFibre using (Over)
open import FifthCubicBridge using (module On)
open import CubicJamesDescent using (module Degree)
import StemSeven.EtaPre as P
import EtaAdjointBoundary

module D = Degree 17
module V = M.InDegree 10
module J = M.InDegree 20
module W = GroupStr (snd D.J₂)
module X = GroupStr (snd D.A)
K = π'Gr 10 M.stage
H = π'Gr 11 (S₊∙ 5)
Z = π'Gr 21 (S₊∙ 5)
Detects = {U : Group₀} (f : GroupHom D.J₂ U) → Divides 3 f → Reflects 3 f

Correction : fst D.J₂ → Type₀
Correction x = Σ[ z ∈ D.Z₀ ] Σ[ t ∈ fst K ] Period 3 D.K ∣ z ∣₂ × isInKer V.realize t ×
  (fst (P.With.At.by z M.stage) t ≡ x)

private
  module A = GroupStr (snd H)
  small : {B : Pointed₀} (z : D.Z₀) → Period 3 D.K ∣ z ∣₂ →
    (x : π' 11 B) → Period 3 (π'Gr 20 B) (fst (P.With.At.by z B) x)
  small {B} z p = S.elim (λ _ → S.isSetPathImplicit) λ g →
    send {n = 3} (π'∘∙Hom 20 g) _ (send {n = 3} (suspMapπ'Hom 19) ∣ z ∣₂ p)

  module At (h : James) (a : Agreement h) (s : Over h) (e : On.Base h a s) where
    module B = On.By h a s e
    module L = EtaAdjointBoundary.On h
    module F = B.F
    R = π'Gr 20 F.fib
    module Y = GroupStr (snd R)
    module U = GroupStr (snd B.H)
    c = fst (L.δ 10) ∣ idfun∙ _ ∣₂
    j = π'∘∙Hom 20 B.j
    j₀ = π'∘∙Hom 10 B.j
    proj = compGroupHom (F.fib→A 10) (GroupIso→GroupHom V.adj)
    scale = Torsion.scale D.J₂ (π'-comm 19 {A = M.stage}) 3

    abstract
      dies : Killed 30 H → (u : fst K) (v : fst B.H) →
        fst j₀ u ≡ c U.· U.inv (pos 3 ℤ[ B.H ]· v) →
        isInKer V.realize (pos 10 ℤ[ K ]· u)
      dies bound u v k = homPresℤ· V.realize u (pos 10) ∙ cong (pos 10 ℤ[ H ]·_)
        (cong (Iso.fun (fst V.adj)) (sym (B.same 10 u)) ∙ cong (fst proj) k
          ∙ pres· (snd proj) c _ ∙ cong₂ A._·_
            (cong (Iso.fun (fst V.adj)) (L.zero 10 ∣ idfun∙ _ ∣₂) ∙ pres1 (snd V.adj))
            (presinv (snd proj) _ ∙ cong A.inv (homPresℤ· proj v (pos 3))) ∙ A.·IdL _)
        ∙ presinv (snd (Torsion.scale H (π'-comm 10 {A = S₊∙ 5}) 10)) _
        ∙ cong A.inv (sym (multiply H (fst proj v) 10 3) ∙ bound _) ∙ GroupTheory.inv1g H

      agrees : Detects → (x y : fst D.J₂) → Period 3 D.J₂ x → Period 3 D.J₂ y →
        fst j x ≡ fst j y → x ≡ y
      agrees test x y u v l = GroupTheory.·CancelR D.J₂ (W.inv y)
        (test j (B.J.divides-top 17 1 refl) _ (pres· (snd scale) x _
          ∙ cong₂ W._·_ u (presinv (snd scale) y ∙ cong W.inv v ∙ GroupTheory.inv1g D.J₂)
          ∙ W.·IdR _) (pres· (snd j) x _ ∙ cong₂ Y._·_ l (presinv (snd j) y)
          ∙ Y.·InvR _) ∙ sym (W.·InvR y))

      compare : (z : D.Z₀) → Period 3 D.K ∣ z ∣₂ →
        (u : fst K) (v : fst B.H) → fst j₀ u ≡ c U.· U.inv (pos 3 ℤ[ B.H ]· v) →
        fst j (fst (P.With.At.by z M.stage) (pos 10 ℤ[ K ]· u)) ≡
          fst (L.δ 20) (fst D.E ∣ z ∣₂)
      compare z per u v t = P.With.commute z B.j (pos 10 ℤ[ K ]· u)
        ∙ cong (fst f) (homPresℤ· j₀ u (pos 10))
        ∙ homPresℤ· f (fst j₀ u) (pos 10)
        ∙ sym (Y.·IdR _) ∙ snd (inverse 3 10 1 3 refl) R _ (small z per (fst j₀ u))
        ∙ cong (fst f) t ∙ pres· (snd f) c _
        ∙ cong (fst f c Y.·_) (presinv (snd f) _ ∙ cong Y.inv
          (homPresℤ· f v (pos 3) ∙ small z per v) ∙ GroupTheory.inv1g R)
        ∙ Y.·IdR _ ∙ sym (cong (fst (L.δ 20))
          (cong ∣_∣₂ (sym (∘∙-idʳ (suspMap 21 (suspMap 20 (suspMap 19 z)))))) ∙ L.natural z ∣ idfun∙ _ ∣₂)
        where
        f : GroupHom B.H R
        f = P.With.At.by z F.fib

      correct : Detects → Killed 30 H → Killed 12 D.K → isSurjective D.E →
        (x : fst D.J₂) → Period 3 D.J₂ x → isInKer J.realize x → T.∥ Correction x ∥₁
      correct test bound order onto x per q = T.rec T.squash₁ (λ { (v , t) →
        T.rec T.squash₁ (λ { (z , a) → use (pos 4 ℤ[ D.K ]· z)
          (sym (multiply D.K z 3 4) ∙ order z)
          (homPresℤ· h₀ z (pos 4) ∙ cong (pos 4 ℤ[ R ]·_) (cong (fst (L.δ 20)) a ∙ t)
            ∙ sym (Y.·IdR _) ∙ snd (inverse 3 4 1 1 refl) R _ (send {n = 3} j x per)) })
        (onto v) }) (L.exact 20 (fst j x) (B.same 20 x
          ∙ isoFunInjective (fst J.adj) _ (1π' 21) (q ∙ sym (pres1 (snd J.adj)))))
        where
        h₀ : GroupHom D.K R
        h₀ = compGroupHom D.E (L.δ 20)
        use : (z : fst D.K) → Period 3 D.K z → fst h₀ z ≡ fst j x → T.∥ Correction x ∥₁
        use = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → isPropΠ λ _ → T.squash₁)) λ z p e →
          T.map (λ { (u , v , t) → z , (pos 10 ℤ[ K ]· u) , p , dies bound u v t ,
            agrees test _ x (small z p _) per (compare z p u v t ∙ e) }) (B.cokernel c)

abstract
  correct : Detects → Killed 30 H → Killed 12 D.K → isSurjective D.E →
    (x : fst D.J₂) → Period 3 D.J₂ x → isInKer J.realize x → T.∥ Correction x ∥₁
  correct test bound order onto x per q = T.rec T.squash₁ (λ { (h , a) → T.rec T.squash₁
    (λ { (s , e) → At.correct h a s e test bound order onto x per q }) (On.marked h a) }) exists
