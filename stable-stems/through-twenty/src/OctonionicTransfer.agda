{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module OctonionicTransfer where

-- Double suspension of δ∘g and the octonionic coordinate of the
-- Whitehead square with coefficient Eg, in every source degree.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Foundations.Pointed using (_∘∙_)
open import Cubical.Data.Sum.Properties using (isSet⊎)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
import StemSeven.Signs as Signs
import NineKernel
import OctonionicTrace
import OctonionicSplitting as Oct
import OctonionicSquare as O
open IsGroupHom

module At (m : ℕ) where
  open OctonionicTrace.At m public using (U; A₈; E₇; E₈; P; put; put₉; step; e; trace; head)
  A₇ = π'Gr m (S₊∙ 7)
  A₉ = π'Gr (suc (suc m)) (S₊∙ 9)
  V = π'Gr m (S₊∙ 14)
  E² = compGroupHom E₇ E₈

  δ· : fst V → fst A₇
  δ· = T.rec T.squash₂ (λ g → T.map (_∘∙ g) O.δ)

  private
    module G = GroupStr (snd A₇)
    module H = GroupStr (snd A₈)
    module F = GroupStr (snd U)
    module B = GroupStr (snd A₉)
    module Axis = Signs.At U
    module Up = Signs.At A₉

  abstract
    tail : (x : fst A₇) → fst (fst e) (F.1g , x) ≡ fst E₇ x
    tail x = Oct.formula m F.1g x ∙ cong (H._· fst E₇ x) (pres1 (snd put)) ∙ H.·IdL _

    off : (x : fst A₇) → isInKer trace (fst E₇ x)
    off x = cong (fst trace) (sym (tail x)) ∙ cong fst (retEq (fst e) (F.1g , x))

    signed : (x : fst V) →
      Axis.Signed (pos 2 ℤ[ U ]· fst step x) (fst trace (fst P (fst step x)))
    signed = T.elim (λ _ → isSet⊎ (isProp→isSet (F.is-set _ _)) (isProp→isSet (F.is-set _ _)))
      λ g → let module X = O.On m g in
        subst (λ u → Axis.Signed u (fst trace X.square))
          (cong fst (retEq (fst e) (pos 2 ℤ[ U ]· X.top , G.inv X.bottom)))
          (Axis.map trace X.coordinates)

    doubled : (x : fst V) →
      pos 2 ℤ[ A₉ ]· fst put₉ (fst step x) ≡ fst E² (δ· x)
    doubled = T.elim (λ _ → isProp→isSet (B.is-set _ _)) λ g →
      let module X = O.On m g
          b = pos 2 ℤ[ U ]· X.top
          killed = Up.zero (Up.map E₈ X.coordinates) (NineKernel.James.Degree.killed 6 m X.top)
          formula = cong (fst E₈) (Oct.formula m b (G.inv X.bottom))
            ∙ pres· (snd E₈) _ _ ∙ cong₂ B._·_
              (homPresℤ· put₉ X.top (pos 2)) (presinv (snd E²) X.bottom)
      in GroupTheory.·CancelR A₉ (B.inv (fst E² X.bottom))
           (sym formula ∙ killed ∙ sym (B.·InvR _))
