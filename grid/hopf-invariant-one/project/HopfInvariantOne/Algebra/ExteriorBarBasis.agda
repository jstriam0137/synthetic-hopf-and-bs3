{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ExteriorBarBasis where

-- Actual normalized bar cohomology has the genuine F₂ direct-sum basis
-- indexed by natural count vectors of its total homological degree.
-- Every basis generator is identified with an actual ordered primitive
-- word cocycle. All ordered words with the same counts represent the
-- same class, by the proved comparison coordinates.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.DirectSumSelection as Selection
import HopfInvariantOne.Algebra.FiniteDirectSumCoordinates as Coordinates
import HopfInvariantOne.Algebra.ExteriorFiniteIndices as Indices
import HopfInvariantOne.Algebra.ExteriorBarKronecker as Kronecker

module Construction (n : ℕ) where
  module K = Kronecker.Construction n using (basisClass; basis-diagonal; basis-off-diagonal; class-diagonal; class-off-diagonal)
  module I = Indices.Construction n using (count-discrete; count-finite)
  module V = Kronecker.Construction.V n using (Index; count; countIndex; representative; represented-index)
  module H = Kronecker.Construction.H n using (Cohomology; equivalence)
  module W = Kronecker.Construction.W n using (Word; class)

  module At (q : ℕ) where
    private
      module S = Selection.Construction (V.Index (suc q)) (λ _ → AC.Scalars) using (Total; basis)
      module C = Coordinates.Canonical (V.Index (suc q)) (I.count-discrete (suc q)) AC.Scalars using
        (equivalence; forward; basis-diagonal; basis-off-diagonal)

    Basis : AbGroup ℓ-zero
    Basis = S.Total

    basis : (a : V.Index (suc q)) → AbGroupHom AC.Scalars Basis
    basis = S.basis

    equivalence : AbGroupEquiv Basis (H.Cohomology q)
    equivalence = compGroupEquiv (C.equivalence (I.count-finite (suc q))) (invGroupEquiv (H.equivalence q))

    private
      realize : (a : V.Index (suc q)) (x : H.Cohomology q .fst)
        → H.equivalence q .fst .fst x a ≡ true
        → ((b : V.Index (suc q)) → ¬ a ≡ b → H.equivalence q .fst .fst x b ≡ false)
        → equivalence .fst .fst (basis a .fst true) ≡ x
      realize a x diagonal offDiagonal = cong (invEq (H.equivalence q .fst)) (funExt coordinates)
        ∙ retEq (H.equivalence q .fst) x
        where
        coordinates : (b : V.Index (suc q))
          → C.forward .fst (basis a .fst true) b ≡ H.equivalence q .fst .fst x b
        coordinates b = cases (I.count-discrete (suc q) a b)
          where
          cases : Dec (a ≡ b) → C.forward .fst (basis a .fst true) b ≡ H.equivalence q .fst .fst x b
          cases (yes same) = cong (C.forward .fst (basis a .fst true)) (sym same) ∙ C.basis-diagonal a true
            ∙ sym (cong (H.equivalence q .fst .fst x) (sym same) ∙ diagonal)
          cases (no unequal) = C.basis-off-diagonal a b unequal true ∙ sym (offDiagonal b unequal)

    on-basis : (a : V.Index (suc q)) → equivalence .fst .fst (basis a .fst true) ≡ K.basisClass q a
    on-basis a = realize a (K.basisClass q a) (K.basis-diagonal q a) (K.basis-off-diagonal q a)

    on-word : (w : W.Word (suc q))
      → equivalence .fst .fst (basis (V.countIndex (suc q) w) .fst true) ≡ W.class q w
    on-word w = realize (V.countIndex (suc q) w) (W.class q w) (K.class-diagonal q w)
      (λ a different → K.class-off-diagonal q w a (λ same → different (sym same)))

    same-count-class : (v w : W.Word (suc q)) → V.countIndex (suc q) v ≡ V.countIndex (suc q) w
      → W.class q v ≡ W.class q w
    same-count-class v w same = sym (on-word v)
      ∙ cong (λ a → equivalence .fst .fst (basis a .fst true)) same ∙ on-word w
