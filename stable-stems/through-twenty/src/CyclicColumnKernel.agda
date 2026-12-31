{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CyclicColumnKernel where

-- For maps from isomorphic cyclic groups the inclusion of images
-- reverses the inclusion of kernels. Only the image of a generator
-- of the smaller column is needed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (ℕ; suc)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import ThreeByThree using (send; Period)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open IsGroupHom

module At {A B D : Group₀} (comm : Comm D) (n : ℕ)
  (e : GroupEquiv (ℤGroup/ suc n) A) (f : GroupEquiv (ℤGroup/ suc n) B)
  (u : GroupHom A D) (v : GroupHom B D) where
  module X = Chart n A e
  module Y = Chart n B f
  point = fst u X.generator

  private
    module S = GroupStr (snd D)
    back = GroupEquiv→GroupHom (compGroupEquiv (invGroupEquiv e) f)
    across = GroupEquiv→GroupHom (compGroupEquiv (invGroupEquiv f) e)
    k : fst B → ℕ
    k x = fst (invEq (fst f) x)
    abstract
      order : (x : fst B) → isInKer v x → (y : fst B) → Period (k x) D (fst v y)
      order x p y = cong (pos (k x) ℤ[ D ]·_) (sym
          (sym (homPresℤ· v Y.generator (pos (k y))) ∙ cong (fst v) (Y.generates y)))
        ∙ send {n = k x} (Torsion.scale D comm (k y)) _
          (sym (homPresℤ· v Y.generator (pos (k x))) ∙ cong (fst v) (Y.generates x) ∙ p)

  abstract
    kernel : isInIm v point → (x : fst B) → isInKer v x → isInKer u (fst across x)
    kernel h x p = cong (fst u) (sym (X.generates _) ∙ cong (λ j → pos (fst j) ℤ[ A ]· X.generator)
        (retEq (fst e) (invEq (fst f) x)))
      ∙ homPresℤ· u X.generator (pos (k x))
      ∙ T.rec (S.is-set _ _) (λ { (y , t) → cong (pos (k x) ℤ[ D ]·_) (sym t) ∙ order x p y }) h

    bounded : (m : ℕ) → ((y : fst A) → isInKer u y → Period m A y) →
      isInIm v point → (x : fst B) → isInKer v x → Period m B x
    bounded m small h x p = subst (Period m B)
      (cong (fst (fst f)) (retEq (fst e) (invEq (fst f) x)) ∙ secEq (fst f) x)
      (send {n = m} back _ (small _ (kernel h x p)))
