{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.Cutoff17JointSyzygy where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; discreteℕ)
open import Cubical.Data.List using (List; []; _∷_; _++_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom; trivGroupHom)
open import Cubical.Relation.Nullary using (yes; no)
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
import HopfInvariantOne.Algebra.Cutoff17ThirdSyzygyWords as M
import HopfInvariantOne.Algebra.Cutoff17BarOperations as Op
import HopfInvariantOne.Algebra.AdemWordCancellation as Reduce
import HopfInvariantOne.Algebra.PrimaryAdem as Sq

module At {ℓ} (G : AbGroup ℓ) (act : Sq.SquareAction G)
  (two : (x : G .fst) → AbGroupStr._+_ (G .snd) x x ≡ AbGroupStr.0g (G .snd)) where
  private module H = AbGroupStr (G .snd)
  private module O = Op.At G act using (op; compose)
  private module R = Reduce.At G act two using (module S; module With)
  Vec = ΠAbGroup {X = ℕ} (λ _ → G)
  private module V = AbGroupStr (Vec .snd)
  proj : ℕ → AbGroupHom Vec G
  proj j .fst v = v j
  proj j .snd = makeIsGroupHom λ _ _ → refl
  column : List M.Entry → AbGroupHom Vec G
  column [] = trivGroupHom
  column ((w , j) ∷ xs) = addGroupHom Vec G (compGroupHom (proj j) (O.op w)) (column xs)
  all-seconds : AbGroupHom Vec Vec
  all-seconds .fst v j = column (M.second j) .fst v
  all-seconds .snd = makeIsGroupHom λ x y → funExt λ j → IsGroupHom.pres· (column (M.second j) .snd) x y
  composite = compGroupHom all-seconds (column M.third)
  only : ℕ → G .fst → Vec .fst
  only j x k with discreteℕ j k
  ... | yes _ = x
  ... | no _ = H.0g
  private
    op-at : (w : Word) (x : G .fst) → O.op w .fst x ≡ R.S.evaluate w x
    op-at [] x = refl
    op-at (i ∷ w) x = cong (Sq.SquareAction.Sq act i .fst) (op-at w x)
    append : (x : G .fst) (a b : List Word) → R.With.read x (a ++ b) ≡ R.With.read x a H.+ R.With.read x b
    append x [] b = sym (H.+IdL _)
    append x (a ∷ as) b = cong (H._+_ (R.S.evaluate a x)) (append x as b) ∙ H.+Assoc _ _ _
    row : (j : ℕ) (x : G .fst) (p : Word) (as : List M.Entry) →
      O.op p .fst (column as .fst (only j x)) ≡ R.With.read x (M.terms-on j p as)
    row j x p [] = IsGroupHom.pres1 (O.op p .snd)
    row j x p ((w , k) ∷ as) with discreteℕ j k
    ... | yes eq = IsGroupHom.pres· (O.op p .snd) (O.op w .fst x) (column as .fst (only j x))
      ∙ cong₂ H._+_ (sym (cong (λ h → h .fst x) (O.compose p w)) ∙ op-at (p ++ w) x) (row j x p as)
    ... | no neq = cong (O.op p .fst) (cong (λ v → v H.+ column as .fst (only j x)) (IsGroupHom.pres1 (O.op w .snd)) ∙ H.+IdL _)
      ∙ row j x p as
    rows : (j : ℕ) (x : G .fst) (ps : List M.Entry) →
      column ps .fst (all-seconds .fst (only j x)) ≡ R.With.read x (M.compose-column j ps)
    rows j x [] = refl
    rows j x ((p , k) ∷ ps) = cong₂ H._+_ (row j x p (M.second k)) (rows j x ps)
      ∙ sym (append x (M.terms-on j p (M.second k)) (M.compose-column j ps))
  packed : G .fst → G .fst → G .fst → G .fst → G .fst → Vec .fst
  packed a b c d e = only 0 a V.+ (only 1 b V.+ (only 2 c V.+ (only 3 d V.+ only 4 e)))
  abstract
    vanishes : (a b c d e : G .fst) → composite .fst (packed a b c d e) ≡ H.0g
    vanishes a b c d e = combine (only 0 a) _ (rows 0 a M.third ∙ M.At.vanishes1 G act two a)
      (combine (only 1 b) _ (rows 1 b M.third ∙ M.At.vanishes2 G act two b)
      (combine (only 2 c) _ (rows 2 c M.third ∙ M.At.vanishes4 G act two c)
      (combine (only 3 d) (only 4 e) (rows 3 d M.third ∙ M.At.vanishes8 G act two d)
      (rows 4 e M.third ∙ M.At.vanishes16 G act two e))))
      where
      combine : (x y : Vec .fst) → composite .fst x ≡ H.0g → composite .fst y ≡ H.0g → composite .fst (x V.+ y) ≡ H.0g
      combine x y hx hy = IsGroupHom.pres· (composite .snd) x y ∙ cong₂ H._+_ hx hy ∙ H.+IdL H.0g
