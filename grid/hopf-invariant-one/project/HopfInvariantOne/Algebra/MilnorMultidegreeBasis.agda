{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.MilnorMultidegreeBasis where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc; predℕ; isSetℕ; znots; discreteℕ)
open import Cubical.Data.Sigma using (Σ≡Prop; _×_)
open import Cubical.Data.Bool using (Bool; false; true; not; _and_; isSetBool; false≢true; and-zeroʳ)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Nat.Order using (¬-<-zero)
open import Cubical.Data.FinData.Base using (Fin)
open import Cubical.Relation.Nullary using (no; yes; ¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.FreeComMonoids.Base as FC
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; compGroupHom; GroupEquiv→GroupHom; makeIsGroupHom; trivGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.MilnorAdmissibleExponents as Exp
import HopfInvariantOne.Algebra.MilnorSlotExponentPresentation as Present
import HopfInvariantOne.Algebra.MayBinaryRectangleNormalization as Erasure
import HopfInvariantOne.Algebra.MilnorNormalizationBasis as N
import HopfInvariantOne.Algebra.MilnorNormalized as MN
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
import HopfInvariantOne.Algebra.DirectSumEquivalences as Reindex
import HopfInvariantOne.Algebra.PolynomialSubsetBasis as Basis
import HopfInvariantOne.Algebra.DirectSumSelection as DS

private
  same : ℕ → ℕ → Bool
  same a b with discreteℕ a b
  ... | yes _ = true
  ... | no _ = false
  sound : ∀ a b → same a b ≡ true → a ≡ b
  sound a b e with discreteℕ a b
  ... | yes p = p
  ... | no _ = Empty.rec (false≢true e)
  complete : ∀ a b → a ≡ b → same a b ≡ true
  complete a b e with discreteℕ a b
  ... | yes _ = refl
  ... | no p = Empty.rec (p e)

module At (n : ℕ) (d : Fin n → ℕ) where
  module P = Present.At n
  module E = Erasure.Construction n 0 0
  Rows = (s : Fin n) → Exp.InDegree.Exponents (suc (d s))
  shape : Rows → P.DigitsBySlot
  shape r s = r s .fst , r s .snd .fst
  monomial : Rows → P.M.Monomial
  monomial r = P.encode (shape r)
  component : P.M.Monomial → Fin n → ℕ
  component m s = Exp.degree 0 (P.decode m s .fst)
  keep : P.M.Monomial → Bool
  keep m = N.allFin n (λ s → same (component m s) (suc (d s)))
  module B = Basis.Construction P.W.Variable keep
  module Free = DS.Construction Rows (λ _ → Scalars)

  selected : ∀ r → keep (monomial r) ≡ true
  selected r = N.all-complete n _ λ s → complete _ _
    (cong (λ z → Exp.degree 0 (z s .fst)) (Iso.ret P.presentation (shape r)) ∙ r s .snd .snd)
  private
    degree-at : (z : B.D.Index) (s : Fin n) → component (z .fst) s ≡ suc (d s)
    degree-at (m , e) s = sound _ _ (N.all-sound n _ e s)
    back : B.D.Index → Rows
    back z s = P.decode (z .fst) s .fst , P.decode (z .fst) s .snd , degree-at z s

  index : Iso Rows B.D.Index
  Iso.fun index r = monomial r , selected r
  Iso.inv index = back
  Iso.sec index z = Σ≡Prop (λ _ → isSetBool _ _) (Iso.sec P.presentation (z .fst))
  Iso.ret index r = funExt λ s → Σ≡Prop (λ xs → isProp× (Exp.trimmed-prop xs) (isSetℕ _ _))
    (cong (λ z → z s .fst) (Iso.ret P.presentation (shape r)))
  private module Change = Reindex.Reindex Rows B.D.Index (isoToEquiv index) Scalars

  basis : AbGroupEquiv Free.Total B.Selected.Group
  basis = compGroupEquiv Change.equivalence B.equivalence
  representative : ∀ r → basis .fst .fst (Free.basis r .fst true) .fst ≡ B.P.monomial-value (monomial r)
  representative r = B.on-basis (Iso.fun index r)

  private
    row-other : (s t : Fin n) (f : ℕ → ℕ) (v : List ℕ) → ¬ (s ≡ t)
      → N.emptySlot n s (P.make (λ j → t , f j) v) ≡ true
    row-other s t f [] away = Erasure.emptySlot-unit n s
    row-other s t f (r ∷ rs) away = Erasure.emptySlot-product n s _ _
      ∙ cong₂ _and_ (E.emptySlot-power-other s t (f 0) r away)
        (row-other s t (λ j → f (suc j)) rs away)
    row-positive : (s : Fin n) (f : ℕ → ℕ) (r : ℕ) (rs : List ℕ) → Exp.Trimmed (r ∷ rs)
      → N.emptySlot n s (P.make (λ j → s , f j) (r ∷ rs)) ≡ false
    row-positive s f zero [] trim = Empty.rec (¬-<-zero trim)
    row-positive s f (suc r) [] trim = Erasure.emptySlot-product n s _ _
      ∙ cong (_and N.emptySlot n s FC.ε) (E.emptySlot-power-self s (f 0) (suc r))
    row-positive s f r (u ∷ us) trim = Erasure.emptySlot-product n s _ _
      ∙ cong (_ and_) (row-positive s (λ j → f (suc j)) u us trim)
      ∙ and-zeroʳ _
    in-own-slot : ∀ s (a : Exp.InDegree.Exponents (suc (d s))) →
      N.emptySlot n s (P.make (λ j → s , j) (a .fst)) ≡ false
    in-own-slot s ([] , trim , eq) = Empty.rec (znots eq)
    in-own-slot s ((r ∷ rs) , trim , eq) = row-positive s (λ j → j) r rs trim
    occupied : ∀ r s → N.emptySlot n s (monomial r) ≡ false
    occupied r s = E.emptySlot-productFin s n _ ∙ Erasure.allFin-single n s false _
      (in-own-slot s (r s)) (λ t neq → row-other s t (λ j → j) (r t .fst) (λ p → neq (sym p)))
  normalized : ∀ r → MN.Normalized n (B.P.monomial-value (monomial r))
  normalized r = N.monomial-normal n (monomial r)
    (N.all-complete n _ λ s → cong not (occupied r s))

  private
    target = ΠAbGroup {X = Fin n} (λ _ → Full.A (predℕ n))
    tests : AbGroupHom (Full.A n) target
    tests = MN.Normalized.tests n
    tested = compGroupHom (compGroupHom (GroupEquiv→GroupHom basis) B.Selected.inclusion) tests
    killed : ∀ r b → tested .fst (Free.basis r .fst b) ≡ AbGroupStr.0g (target .snd)
    killed r false = IsGroupHom.pres1 (compGroupHom (Free.basis r) tested .snd)
    killed r true = cong (tests .fst) (representative r) ∙ funExt (normalized r)
    all-killed = Free.hom-agreement target tested trivGroupHom killed
  include-normalized : AbGroupHom B.Selected.Group (MN.N n)
  include-normalized .fst x = x .fst , cong (λ y → tests .fst (y .fst)) (sym (secEq (basis .fst) x))
    ∙ all-killed (invEq (basis .fst) x)
  include-normalized .snd = makeIsGroupHom λ _ _ → kerGroup≡ tests refl
