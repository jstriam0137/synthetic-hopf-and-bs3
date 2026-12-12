{-# OPTIONS --safe --cubical --lossy-unification #-}
module StemThree.LowSyzygyClosure where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Fin.Base using (Fin; fzero; fsuc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; 0ₕ∙)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates)
import HopfInvariantOne.Geometry.GradedSquareSpan as Gr
import HopfInvariantOne.Geometry.SteenrodLayerRealization as R
import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Embed
import HopfInvariantOne.Geometry.ExpressionsIntoTotal as Unshifted
import HopfInvariantOne.Geometry.ShiftedExpressionsIntoTotal as Shifted
import HopfInvariantOne.Geometry.TotalModTwoExponent as Exp
import HopfInvariantOne.SteenrodSource.TotalSquares as Ops
import HopfInvariantOne.SteenrodSource.TotalAdem as Adem
import StemThree.LowObservationExpressions as W
import StemThree.LowSqCertificates as Cert

module At (X : Pointed₀) (g : W.E.Generators (R.CohomologySquares X)) where
  private
    module M = Ops.Construction (X .fst) using (total; Sq)
    module A = Adem.Construction (X .fst) using (action)
    module H = AbGroupStr (M.total .snd)
    open H using (_+_; 0g; +IdR; +IdL; +Assoc; +Comm)
    module C = Cert.At M.total A.action (Exp.At.double-zero (X .fst))
    module E = Embed.At X using (embed; faithful)
    module T = Unshifted.At X (Fin 3) (EMCoordinates.degree W.first)
    module S = Shifted.At X (Fin 3) (EMCoordinates.degree W.second)
    cohom = R.CohomologySquares X
    v : Fin 3 → M.total .fst
    v j = E.embed (EMCoordinates.degree W.first j) .fst (g j)
    a = v fzero
    b = v (fsuc fzero)
    c = v (fsuc (fsuc fzero))
    op : ℕ → M.total .fst → M.total .fst
    op i = M.Sq i .fst
    x = op 1 (op 1 c)
    y = op 1 (op 2 (op 1 b))
    z = op 1 (op 4 a)
    u = op 2 (op 2 b)
    v' = op 2 (op 3 a)
    w = op 4 (op 1 a)
    t2 : M.total .fst
    t2 = op 1 a + 0g
    t4 : M.total .fst
    t4 = op 2 b + (op 3 a + 0g)
    t5 : M.total .fst
    t5 = op 1 c + (op 2 (op 1 b) + (op 4 a + 0g))
    push1 : (i : ℕ) (p : M.total .fst) → op i (p + 0g) ≡ op i p
    push1 i p = cong (op i) (+IdR p)
    push2 : (i : ℕ) (p q : M.total .fst) → op i (p + (q + 0g)) ≡ op i p + op i q
    push2 i p q = IsGroupHom.pres· (M.Sq i .snd) p (q + 0g) ∙ cong (op i p +_) (push1 i q)
    push3 : (i : ℕ) (p q r : M.total .fst) → op i (p + (q + (r + 0g))) ≡ op i p + (op i q + op i r)
    push3 i p q r = IsGroupHom.pres· (M.Sq i .snd) p (q + (r + 0g)) ∙ cong (op i p +_) (push2 i q r)
    swap : (p q r : M.total .fst) → p + (q + r) ≡ q + (p + r)
    swap p q r = +Assoc p q r ∙ cong (_+ r) (+Comm p q) ∙ sym (+Assoc q p r)
    kill-x : x ≡ 0g
    kill-x = sym (+IdR x) ∙ C.column4 c
    kill-yu : y + u ≡ 0g
    kill-yu = cong (y +_) (sym (+IdR u)) ∙ C.column2 b
    kill-zvw : z + (v' + w) ≡ 0g
    kill-zvw = cong (λ p → z + (v' + p)) (sym (+IdR w)) ∙ C.column1 a
    total-zero : op 1 t5 + (op 2 t4 + (op 4 t2 + 0g)) ≡ 0g
    total-zero = cong₂ _+_ (push3 1 (op 1 c) (op 2 (op 1 b)) (op 4 a))
      (cong₂ _+_ (push2 2 (op 2 b) (op 3 a)) (cong (_+ 0g) (push1 4 (op 1 a)) ∙ +IdR w))
      ∙ sym (+Assoc x (y + z) ((u + v') + w))
      ∙ cong (x +_) (sym (+Assoc y z ((u + v') + w)))
      ∙ cong (λ p → x + (y + (z + p))) (sym (+Assoc u v' w))
      ∙ cong (λ p → x + (y + p)) (swap z u (v' + w))
      ∙ cong (x +_) (+Assoc y u (z + (v' + w)))
      ∙ cong₂ _+_ kill-x (cong₂ _+_ kill-yu kill-zvw ∙ +IdR 0g) ∙ +IdR 0g
  columns : W.T.Generators (Gr.shift cohom)
  columns j = W.E.evaluate cohom g (W.relation j)
  private
    total-values : Fin 3 → M.total .fst
    total-values (0 , _) = t2
    total-values (1 , _) = t4
    total-values (suc (suc _) , _) = t5
    same : (j : Fin 3) → E.embed (suc (EMCoordinates.degree W.second j)) .fst (columns j) ≡ total-values j
    same (0 , _) = T.comparison g W.r2
    same (1 , _) = T.comparison g W.r4
    same (suc (suc _) , _) = T.comparison g W.r5
  abstract
    closes : W.T.evaluate (Gr.shift cohom) columns W.third ≡ 0ₕ∙ 25
    closes = E.faithful 25 _ _ (S.comparison columns W.third
      ∙ cong (λ p → S.evaluate p W.third) (funExt same)
      ∙ total-zero ∙ sym (IsGroupHom.pres1 (E.embed 25 .snd)))
