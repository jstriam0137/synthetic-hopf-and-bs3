{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module JamesColumnRange where

-- The cubic cofibre comparison transports a multiplication square
-- whenever the first group of the model has no three-torsion and
-- the next has exponent prime to three.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; +-comm)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (BijectionIsoToGroupEquiv)
open import HopfKernel.AttachmentKernel using (post-surjective; post-injective)
open import StemSeven.TorsionTransfer using (Inverse)
open import RelativeMultiple using (Killed)
open import PrimaryVanishing using (Free)
open import MultipleLift using (Divides; module By)
open import CofibrePowers using (onto)
import PrimaryVanishing
import JamesColumnStep
import StemSeven.JamesStage as Stage

module Compare (m : ℕ) {X Y : Pointed₀} (f : X →∙ Y) (c : isConnectedFun (suc (suc (suc m))) (fst f)) where
  b : BijectionIso (π'Gr m X) (π'Gr m Y)
  BijectionIso.fun b = π'∘∙Hom m f
  BijectionIso.inj b = post-injective m f
    (subst (λ d → isConnectedFun d (fst f)) (+-comm 2 (suc m)) c)
  BijectionIso.surj b = post-surjective m f
    (subst (λ d → isConnectedFun d (fst f)) (+-comm 1 (suc m)) (isConnectedFunSubtr (suc (suc m)) 1 _ c))
  equivalence = BijectionIsoToGroupEquiv b

module At (r l : ℕ) {Y : Pointed₀} (h : Ω (Stage.At.Y r) →∙ Y) where
  open JamesColumnStep.At r l
  module Q = Over Y h

  module On (j : M.stage →∙ Q.F.fib)
      (same : (k : ℕ) (x : fst (π'Gr k M.stage)) → fst (Q.F.fib→A k) (fst (π'∘∙Hom k j) x)
        ≡ fst (π'∘∙Hom k M.read) x)
      (c : isConnectedFun (suc (suc (suc (suc n)))) (fst j)) where
    private module P = Q.ByMap j same

    abstract
      transfer : {T : Pointed₀} (g : T →∙ Y) → isConnectedFun (suc (suc (suc (suc n)))) (fst g) →
        (m : ℕ) → Inverse m 3 → Free 3 (π'Gr (suc n) T) → Killed m (π'Gr (suc (suc n)) T) →
        Divides 3 high → Divides 3 step
      transfer g e m u low-period high-period d = P.square m u
        (onto (π'∘∙Hom (suc (suc n)) g) m high-period (post-surjective (suc (suc n)) g
          (subst (λ k → isConnectedFun k (fst g)) (+-comm 1 (suc (suc (suc n)))) e)))
        (λ x t _ → PrimaryVanishing.At.via 3 (Compare.equivalence (suc n) g e) low-period x t)
        d (By.equivalence 3 (Compare.equivalence (suc n) j c))
