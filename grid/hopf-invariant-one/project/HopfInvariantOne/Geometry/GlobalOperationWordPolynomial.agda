{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.GlobalOperationWordPolynomial where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; zero; suc; discreteℕ)
open import Cubical.Data.Nat.Order using (≤-refl)
open import Cubical.Data.Bool using (true; false; _and_; and-zeroʳ; Bool)
open import Cubical.Data.Sigma using (Σ-syntax)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (¬_; yes; no)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
import Cubical.Data.FinData.Base as F
import Cubical.Data.List as L
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Hom using (HomAbGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.MilnorAdmissibleExponents as Exp
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorMultidegreeBasis as Mixed
import HopfInvariantOne.Algebra.MilnorPositiveDegreePartition as Partition
import HopfInvariantOne.Algebra.MilnorRowConcatenation as Row
import HopfInvariantOne.Algebra.NativePolynomialRowInduction as Ind
import HopfInvariantOne.Geometry.GradedMilnorBarRestriction as Local
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Global
import HopfInvariantOne.Geometry.ActualOperationWordBoundary as Genuine
import HopfInvariantOne.Geometry.StableMilnorBarCoordinates as Bar
import HopfInvariantOne.Geometry.StableNormalizedBarWordPairing as Words
import HopfInvariantOne.Geometry.StableMilnorOffDegree as Off
import HopfInvariantOne.Geometry.OrderedWordTensorEvaluation as E

private
  compare : ∀ n (f g : F.Fin n → ℕ) → ((i : F.Fin n) → f i ≡ g i) ⊎ (Σ[ i ∈ F.Fin n ] (¬ (f i ≡ g i)))
  compare zero f g = inl λ ()
  compare (suc n) f g with discreteℕ (f F.zero) (g F.zero)
  ... | no ne = inr (F.zero , ne)
  ... | yes e with compare n (λ i → f (F.suc i)) (λ i → g (F.suc i))
  ... | inl eq = inl λ { F.zero → e ; (F.suc i) → eq i }
  ... | inr (i , ne) = inr (F.suc i , ne)

letters : ∀ {n q} → Genuine.Tuple n q → E.Tape n
letters t i = t i .fst
degree : ∀ {n} → Row.At.P.DigitsBySlot n → F.Fin n → ℕ
degree r i = Exp.degree 0 (r i .fst)
off : ∀ n q (w : Genuine.Tuple n q) (r : Row.At.P.DigitsBySlot n) (i : F.Fin n) → ¬ (suc (q i) ≡ degree r i) →
 E.read n (letters w) .fst (Row.At.polynomial n r) ≡ false
off (suc n) q w r i ne = cong (E.read (suc n) (letters w) .fst) (sym X.split)
  ∙ E.one n (letters w) u v ∙ cases i ne
  where
  module X = Row.More n r using (head; tail; split)
  u = Row.At.polynomial 1 X.head
  v = Row.At.polynomial n X.tail
  d = degree r F.zero
  index : Exp.InDegree.Exponents d
  index = r F.zero .fst , r F.zero .snd , refl
  left = E.single (w F.zero .fst) .fst u
  right = E.read n (E.tail (letters w)) .fst v
  cases : (j : F.Fin (suc n)) → ¬ (suc (q j) ≡ degree r j) → left and right ≡ false
  cases F.zero wrong = cong (_and right) (Off.At.vanishes d d ≤-refl (w F.zero .fst) index (λ e → wrong (sym (w F.zero .snd) ∙ e)))
  cases (F.suc j) wrong = cong (left and_) (off n (λ k → q (F.suc k)) (λ k → w (F.suc k)) X.tail j wrong) ∙ and-zeroʳ left

module In (range : Global.Cutoffs) where
  module G = Global.In range using (slot; slots; tuple)
  module W = Genuine.In range using (actual)
  point : ∀ n q (w : Genuine.Tuple n q) (r : Mixed.At.Rows n q) →
    Bar.entry (G.slots n q) (Words.input (G.slots n q) (W.actual n q w)) (G.tuple n q r)
      ≡ E.read n (letters w) .fst (Row.At.polynomial n (Mixed.At.shape n q r))
  point zero q w r = Words.matching L.[] tt (λ ())
  point (suc n) q w r = cong₂ _and_ (Words.One.value (G.slot (q F.zero)) (r F.zero) (w F.zero))
    (point n (λ i → q (F.suc i)) (λ i → w (F.suc i)) (λ i → r (F.suc i)))
    ∙ sym (E.one n (letters w) (Row.At.polynomial 1 X.head) (Row.At.polynomial n X.tail))
    ∙ cong (E.read (suc n) (letters w) .fst) X.split
    where module X = Row.More n (Mixed.At.shape (suc n) q r) using (head; tail; split)

  module At (n d : ℕ) (p : Partition.At.Profile n d) (w : Genuine.Tuple n (p .fst)) where
    module L₁ = Local.At.Fiber range n d p using (module M; ss; coordinate; evaluate)
    xs = Words.input L₁.ss (W.actual n (p .fst) w)
    z = Bar.pure L₁.ss xs
    private
      module M = L₁.M
      module P = M.P
      φ = E.read n (letters w)
      selected = compGroupHom M.B.Selected.project L₁.evaluate
      at : AbGroupHom (HomAbGroup (Bar.Bar L₁.ss) Scalars) Scalars
      at .fst f = f .fst z
      at .snd = makeIsGroupHom λ _ _ → refl
      ψ = compGroupHom selected at
      axes : ∀ r → ψ .fst (Row.At.polynomial n r) ≡ φ .fst (Row.At.polynomial n r)
      axes r = cases (compare n (λ i → suc (p .fst i)) (degree r))
        where
        m = P.encode r
        cases : ((i : F.Fin n) → suc (p .fst i) ≡ degree r i) ⊎ (Σ[ i ∈ F.Fin n ] ¬ (suc (p .fst i) ≡ degree r i)) →
          ψ .fst (Row.At.polynomial n r) ≡ φ .fst (Row.At.polynomial n r)
        cases (inl eq) = cong (λ v → L₁.evaluate .fst v .fst z) (kerGroup≡ M.B.Selected.discard (M.B.S.select-included M.keep m (M.selected picked) ∙ sym (M.representative picked)))
          ∙ L₁.coordinate picked z ∙ Bar.reads L₁.ss xs (G.tuple n (p .fst) picked) ∙ point n (p .fst) w picked
          where
          picked : M.Rows
          picked i = r i .fst , r i .snd , sym (eq i)
        cases (inr (i , ne)) = cong (λ v → L₁.evaluate .fst v .fst z) (kerGroup≡ M.B.Selected.discard (M.B.S.select-excluded M.keep m (miss (M.keep m) refl)))
          ∙ cong (λ f → f .fst z) (IsGroupHom.pres1 (L₁.evaluate .snd)) ∙ sym (off n (p .fst) w r i ne)
          where
          miss : (b : Bool) → M.keep m ≡ b → M.keep m ≡ false
          miss false e = e
          miss true e = Empty.rec (ne (sym (Iso.inv M.index (m , e) i .snd .snd)
            ∙ cong (λ rows → degree rows i) (Iso.ret P.presentation r)))
    polynomial : ∀ v → L₁.evaluate .fst (M.B.Selected.project .fst v) .fst z ≡ E.read n (letters w) .fst v
    polynomial = Ind.At.on-rows n Scalars ψ φ axes
