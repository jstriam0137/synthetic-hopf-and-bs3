{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesCrossLift where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv using (fiber; invEq; retEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; invIso)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (cong-∙; lCancel; lUnit; rUnit; rCancel; assoc)
open import Cubical.Data.Unit using (tt; Unit)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos; abs; ℤ)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Susp using (Susp; Susp∙; north; south; merid; suspFun)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→pres∙; ΩfunExtIso)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom; IsoΩSphereMap)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import CellObstruction using (Null; free; pointed; attach)
import LoopSquare
open ST using (∣_∣₂)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open IsGroupHom

open import StemSeven.JamesReading using (module M)
open import HopfKernel.AttachmentKernel using (post-surjective)
import FibreProductSection
import QuaternionicDoubleLift
import PolarizedProjection as O
import LowMoore

conn : isConnected 3 (typ M.Q.fib)
conn = isConnectedFun→isConnected 3 (isConnectedFunCancel (fst M.rim) (λ _ → tt) 2
  (isConnectedFunSubtr 2 8 _ M.rim-connected)
  (isConnected→isConnectedFun 3 (isConnectedSubtr 3 5 (sphereConnected 7))))

module Pairs = FibreProductSection.At M.bottom conn
module Two = LowMoore.Space 8 2
d : S₊∙ 10 →∙ S₊∙ 10
d = suspFun (fst Two.degree) , refl

private
  open O.Product using (product; unit-left; unit-right)
  F = M.Q.fib
  abstract
    factors : (l : S₊∙ 7 →∙ F) → T.∥ Σ[ u ∈ (S₊∙ 7 →∙ S₊∙ 7) ] M.rim ∘∙ u ≡ l ∥₁
    factors l = T.rec T.squash₁ (λ { (v , t) → choose v t })
      (post-surjective 6 M.rim (isConnectedFunSubtr 8 2 _ M.rim-connected) ∣ l ∣₂)
      where
      choose : (v : π' 7 (S₊∙ 7)) → fst (π'∘∙Hom 6 M.rim) v ≡ ∣ l ∣₂ →
        T.∥ Σ[ u ∈ (S₊∙ 7 →∙ S₊∙ 7) ] M.rim ∘∙ u ≡ l ∥₁
      choose = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁)) λ u t →
        T.map (u ,_) (Iso.fun (ST.PathIdTrunc₀Iso {a = M.rim ∘∙ u} {b = l}) t)

    -- Both maps factor through the same rim. Multiplication on S⁷
    -- therefore supplies the required product with arbitrary axes.
    seven : (l r : S₊∙ 7 →∙ F) → Pairs.Left.Product l {6} r
    seven l r = T.rec2 T.squash₁ (λ { (u , s) (v , t) →
      T.∣ (λ y x → fst M.rim (product (fst u x) (fst v y))) ,
        funExt (λ x → cong (fst M.rim) (cong (product (fst u x)) (snd v)
          ∙ unit-right (fst u x)) ∙ cong (λ z → fst z x) s) ,
        (λ y → cong (fst M.rim) (cong (λ w → product w (fst v y)) (snd u)
          ∙ unit-left (fst v y)) ∙ cong (λ z → fst z y) t) ∣₁ })
        (factors l) (factors r)

  module For (l : S₊∙ 7 →∙ F) where
    open Pairs.Left l
    high : (x : π' 7 F) → isInIm (π'∘∙Hom 6 C.p) (fst (M.Q.fib→A 6) x)
    high = ST.elim (λ _ → isProp→isSet T.squash₁) λ r → into r (seven l r)
    module Result = QuaternionicDoubleLift.Test C.p C.lifts high

    abstract
      hit : (r : S₊∙ 10 →∙ F) → isInIm (π'∘∙Hom 9 C.p) ∣ Pairs.proj ∘∙ (r ∘∙ d) ∣₂
      hit r = let b = Pairs.proj ∘∙ r
                  f = π'∘∙Hom 9 b
        in subst (isInIm (π'∘∙Hom 9 C.p))
          (sym (cong (fst f) Two.suspended ∙ homPresℤ· f ∣ idfun∙ (S₊∙ 10) ∣₂ (pos 2)
            ∙ cong (pos 2 ℤ[ QuaternionicDoubleLift.A ]·_) (cong ∣_∣₂ (∘∙-idˡ b)))
            ∙ cong ∣_∣₂ (∘∙-assoc Pairs.proj r d))
          (Result.doubles ∣ b ∣₂)

abstract
  extensions : (l : S₊∙ 7 →∙ F) (r : S₊∙ 10 →∙ F) → Pairs.Left.Product l {9} (r ∘∙ d)
  extensions l r = Pairs.Left.out l (r ∘∙ d) (For.hit l r)
