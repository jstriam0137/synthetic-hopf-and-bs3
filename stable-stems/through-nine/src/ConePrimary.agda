{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ConePrimary where

-- A degree-ten class annihilated by Sq¹, Sq³, Sq⁴ and Sq⁸ is annihilated
-- by every primary mod-two operation into degree twenty. We allow Sq²
-- to survive, as it does on the bottom class of the cone on η.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Foundations.HLevels using (isPropΠ; isPropΠ2)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.Nat using (ℕ; _+_; inj-m+; znots)
open import Cubical.Data.Nat.Order hiding (eq)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
import Cubical.HITs.FreeComMonoids.Base as FCM
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Cohomology.EilenbergMacLane.Base
  using (coHomRed; coHomRedGr; coHomFun∙; coHomHom∙; 0ₕ∙; coHom≅coHomRed)
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word; Strict; strict-ext; Admissible; degree)
open import HopfInvariantOne.Algebra.BoundedAdmissibleCandidates using (Member; here; next; enumerates)
import HopfInvariantOne.Algebra.AdemWordCancellation as Check
import HopfInvariantOne.SteenrodSource.TotalSquares as Total
import HopfInvariantOne.SteenrodSource.TotalAdem as Adem
import HopfInvariantOne.Geometry.TotalModTwoExponent as Exp
import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Reduced
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural)
import HopfInvariantOne.Geometry.StableReducedWordInclusion as Word
import HopfInvariantOne.SteenrodSource.AdmissibleEvaluation as Ordinary

K = EM∙ ℤ/2 10

private
  module R = Reduced.At K
  module U = Ordinary.Universal 10
  u : R.Red 10
  u = ∣ idfun∙ K ∣₂

  -- These are all admissible words of degree ten, including the top square.
  words : List Word
  words = (6 ∷ 3 ∷ 1 ∷ []) ∷ (7 ∷ 2 ∷ 1 ∷ []) ∷ (7 ∷ 3 ∷ []) ∷ (8 ∷ 2 ∷ [])
    ∷ (9 ∷ 1 ∷ []) ∷ (10 ∷ []) ∷ []

  abstract
    listed : (w : Word) → Admissible w → degree w ≡ 10 → Member w words
    listed w = enumerates 10 w

  All : (Word → Type₀) → List Word → Type₀
  All P [] = Unit
  All P (w ∷ ws) = P w × All P ws

  lookup : {P : Word → Type₀} {w : Word} {ws : List Word} → Member w ws → All P ws → P w
  lookup here z = fst z
  lookup (next i) z = lookup i (snd z)

module Test {X : Pointed₀} (x : X →∙ K)
  (one : SqRed⁺ 10 1 ∣ x ∣₂ ≡ 0ₕ∙ 11)
  (three : SqRed⁺ 10 3 ∣ x ∣₂ ≡ 0ₕ∙ 13)
  (four : SqRed⁺ 10 4 ∣ x ∣₂ ≡ 0ₕ∙ 14)
  (eight : SqRed⁺ 10 8 ∣ x ∣₂ ≡ 0ₕ∙ 18) where
  private
    module E = Reduced.At X
    module T = Total.Construction (typ X)
    module A = AbGroupStr (T.total .snd)
    module O = Adem.Construction (typ X)
    module C = Check.At.With T.total O.action (Exp.At.double-zero (typ X)) (E.embed 10 .fst ∣ x ∣₂)

    Zero : Word → Type₀
    Zero w = C.value w ≡ A.0g

    base : (i : ℕ) → SqRed⁺ 10 i ∣ x ∣₂ ≡ 0ₕ∙ (10 + i) → Zero (i ∷ [])
    base i p = sym (E.word-agrees 10 (i ∷ []) ∣ x ∣₂) ∙ cong (E.embed (10 + i) .fst) p
      ∙ IsGroupHom.pres1 (E.embed (10 + i) .snd)

    after : (i : ℕ) {w : Word} → Zero w → Zero (i ∷ w)
    after i p = cong (T.Sq i .fst) p ∙ IsGroupHom.pres1 (T.Sq i .snd)

    drop : {w : Word} {ws : List Word} → Zero w → C.read ws ≡ A.0g → C.read (w ∷ ws) ≡ A.0g
    drop p q = cong₂ A._+_ p q ∙ A.+IdL A.0g

    cancel : (w : Word) (ws : List Word) → Check.normal-parity 5 (w ∷ ws) ≡ []
      → C.read ws ≡ A.0g → Zero w
    cancel w ws p q = sym (A.+IdR _) ∙ cong (C.value w A.+_) (sym q)
      ∙ C.cancels 5 (w ∷ ws) p

    abstract
      -- Sq⁸Sq² = Sq⁴Sq²Sq⁴ + Sq⁴Sq⁵Sq¹ + Sq⁹Sq¹ + Sq²Sq⁸.
      eight-two : Zero (8 ∷ 2 ∷ [])
      eight-two = cancel (8 ∷ 2 ∷ [])
        ((4 ∷ 2 ∷ 4 ∷ []) ∷ (4 ∷ 5 ∷ 1 ∷ []) ∷ (9 ∷ 1 ∷ []) ∷ (2 ∷ 8 ∷ []) ∷ []) refl
        (drop (after 4 (after 2 (base 4 four))) (drop (after 4 (after 5 (base 1 one)))
          (drop (after 9 (base 1 one)) (drop (after 2 (base 8 eight)) refl))))

      ten : Zero (10 ∷ [])
      ten = cancel (10 ∷ []) ((2 ∷ 8 ∷ []) ∷ (9 ∷ 1 ∷ []) ∷ []) refl
        (drop (after 2 (base 8 eight)) (drop (after 9 (base 1 one)) refl))

      vanishes : All Zero words
      vanishes = after 6 (after 3 (base 1 one)) , after 7 (after 2 (base 1 one)) ,
        after 7 (base 3 three) , eight-two , after 9 (base 1 one) , ten , tt

      natural : (w : Word) → coHomFun∙ (Reduced.output 10 w) x (R.reduced-word 10 w u)
        ≡ E.reduced-word 10 w ∣ x ∣₂
      natural [] = cong ∣_∣₂ (∘∙-idʳ x)
      natural (a ∷ w) = SqRed⁺-natural (Reduced.output 10 w) a x (R.reduced-word 10 w u)
        ∙ cong (SqRed⁺ (Reduced.output 10 w) a) (natural w)

  -- Evaluating a word on the universal class commutes with pullback.
  Killed : U.C.Class → Type₀
  Killed a = (z : R.Red 20) → R.embed 20 .fst z ≡ U.C.inclusion a → coHomFun∙ 20 x z ≡ 0ₕ∙ 20

  abstract
    word : (w : Word) → Admissible w → degree w ≡ 10 → Killed (U.generator w)
    word w adm p = subst Target (Word.output-degree 10 w ∙ cong (10 +_) p) proof
      where
      n : ℕ
      n = Reduced.output 10 w
      Target : ℕ → Type₀
      Target i = (z : R.Red i) → R.embed i .fst z ≡ U.C.inclusion (U.generator w)
        → coHomFun∙ i x z ≡ 0ₕ∙ i
      proof : Target n
      proof z q = cong (coHomFun∙ n x) (R.faithful n _ _ (q
        ∙ sym (U.C.word-inclusion w (10 , U.fundamental))
        ∙ sym (R.word-agrees 10 w u))) ∙ natural w
        ∙ E.faithful n _ _ (E.word-agrees 10 w ∣ x ∣₂
          ∙ lookup {P = Zero} (listed w adm p) vanishes ∙ sym (IsGroupHom.pres1 (E.embed n .snd)))

-- The stable word basis assumes d < n. Here d = n, so the Serre
-- polynomial description also contributes a product of two generators.
-- Its factors must both have degree ten, and their product is Sq¹⁰.
import HopfInvariantOne.Algebra.AdmissiblePolynomialWindow as Window
import HopfInvariantOne.Geometry.EMAdmissibleLetterPolynomial as Letter

private
  V = Strict 10
  weight : V → ℕ
  weight v = 10 + degree (fst v)

  module M = Window.Low V (Window.discrete-strict 10) weight 10 zero-<suc (λ _ → ≤SumLeft)
  module L = Letter.At 10

  empty-word : (w : Word) → Admissible w → degree w ≡ 0 → w ≡ []
  empty-word [] _ _ = refl
  empty-word (a ∷ w) h p = Empty.rec (¬-<-zero (subst (0 <_) p (<≤-trans (fst h) ≤SumLeft)))

  fundamental : M.M
  fundamental = FCM.⟦ [] , tt , zero-<suc ⟧

  abstract
    bottom : (m : M.M) → M.deg m ≡ 10 → m ≡ fundamental
    bottom m p = sym (snd s) ∙ cong FCM.⟦_⟧ (strict-ext
      (empty-word (fst v) (fst (snd v)) (inj-m+ {m = 10} (cong M.deg (snd s) ∙ p))))
      where
      s : M.Single m
      s = M.identify-single m (subst (0 <_) (sym p) zero-<suc)
        (subst (_< 20) (sym p) (9 , refl))
      v : V
      v = fst s

    halves : (a b : ℕ) → 10 ≤ a → 10 ≤ b → a + b ≡ 20 → (a ≡ 10) × (b ≡ 10)
    halves a b pa pb eq = ≤-antisym (≤-+-cancelʳ {k = 10}
      (subst (a + 10 ≤_) eq (≤-+ˡ {k = a} pb))) pa ,
      ≤-antisym (≤-+-cancelˡ {k = 10} (subst (10 + b ≤_) eq (≤-+ʳ {k = b} pa))) pb

  module Monomial (P : M.M → Type₀) (prop : (a : M.M) → isProp (P a))
    (single : (v : V) → degree (fst v) ≡ 10 → P FCM.⟦ v ⟧)
    (square : P (fundamental FCM.· fundamental)) where
    private
      Good : M.M → Type₀
      Good m = M.deg m ≡ 20 → P m

      product : {m n : M.M} → Good m → Good n → Good (m FCM.· n)
      product {m} {n} f g p with splitℕ-< 0 (M.deg m) | splitℕ-< 0 (M.deg n)
      ... | inr e | _ = subst Good (sym (FCM.identityₗ n)
        ∙ cong (FCM._· n) (sym (M.zero-degree-unit m (≤0→≡0 e)))) g p
      ... | inl a | inr e = subst Good (sym (FCM.identityᵣ m)
        ∙ cong (m FCM.·_) (sym (M.zero-degree-unit n (≤0→≡0 e)))) f p
      ... | inl a | inl b = subst P
        (cong₂ FCM._·_ (sym (bottom m (fst d))) (sym (bottom n (snd d)))) square
        where d = halves (M.deg m) (M.deg n) (M.positive-lower m a) (M.positive-lower n b) p

    cover : (m : M.M) → M.deg m ≡ 20 → P m
    cover = FCM.ElimProp.f {B = Good} (isPropΠ λ _ → prop _)
      (λ v p → single v (inj-m+ {m = 10} p))
      (λ p → Empty.rec (znots p)) product

  module FromWords (P : U.C.Class → Type₀) (prop : (a : U.C.Class) → isProp (P a))
    (ok : (w : Word) → Admissible w → degree w ≡ 10 → P (U.generator w)) where
    abstract
      square : P (U.C.cup-square (10 , U.fundamental))
      square = subst P (U.C.top-operation (10 , U.fundamental))
        (ok (10 ∷ []) (zero-<suc , tt , tt) refl)

      cover : (m : M.M) → M.deg m ≡ 20 → P (L.eval m)
      cover = Monomial.cover (λ m → P (L.eval m)) (λ m → prop (L.eval m))
        (λ v → ok (fst v) (fst (snd v))) square

-- Evaluate the actual polynomial basis and then forget the degree tag.
import HopfInvariantOne.Algebra.PolynomialGrading as Grade
import HopfInvariantOne.Algebra.PolynomialSubsetBasis as Select
import HopfInvariantOne.Geometry.BoundedSyntheticSteenrodCompleteness as Complete
import HopfInvariantOne.Geometry.EMAdmissiblePolynomialEvaluation as Evaluate

private
  module G = Grade.Construction V weight
  module S = Select.Construction V (G.in-degree 20)
  module B = S.D.Basis
  module D = Complete.PolynomialDegree 9 20
  module E = Evaluate.At 9 20
  H = coHomRedGr 20 ℤ/2 K

  tag : G.Homogeneous 20 .fst → U.C.Class
  tag z = 20 , D.equivalence .fst .fst z

  abstract
    polynomial : (i : S.D.Index) → Path U.C.Class (20 ,
      D.equivalence .fst .fst (S.equivalence .fst .fst (B.basis i .fst true))) (L.eval (fst i))
    polynomial i = cong tag
      (kerGroup≡ (G.Level.discard 20) (S.on-basis i))
      ∙ E.on-monomial (fst i) (G.in-degree-sound 20 (fst i) (snd i))

  reduce = coHom≅coHomRed 19 ℤ/2 K

  abstract
    chart : AbGroupEquiv B.Total H
    chart = compGroupEquiv S.equivalence (compGroupEquiv D.equivalence reduce)

    generator : (i : S.D.Index) → R.embed 20 .fst (chart .fst .fst (B.basis i .fst true))
      ≡ U.C.inclusion (L.eval (fst i))
    generator i = cong (λ v → U.C.inclusion (20 , v))
      (retEq (reduce .fst) (D.equivalence .fst .fst (S.equivalence .fst .fst (B.basis i .fst true))))
      ∙ cong U.C.inclusion (polynomial i)

abstract
  primary : {X : Pointed₀} (x : X →∙ K)
    → SqRed⁺ 10 1 ∣ x ∣₂ ≡ 0ₕ∙ 11 → SqRed⁺ 10 3 ∣ x ∣₂ ≡ 0ₕ∙ 13
    → SqRed⁺ 10 4 ∣ x ∣₂ ≡ 0ₕ∙ 14 → SqRed⁺ 10 8 ∣ x ∣₂ ≡ 0ₕ∙ 18
    → (z : coHomRed 20 ℤ/2 K) → coHomFun∙ 20 x z ≡ 0ₕ∙ 20
  primary {X} x one three four eight z = cong (coHomFun∙ 20 x) (sym (secEq (fst chart) z))
    ∙ all (invEq (fst chart) z)
    where
    module T = Test x one three four eight
    module W = FromWords T.Killed (λ _ → isPropΠ2 λ _ _ → ST.squash₂ _ _) T.word
    module A = AbGroupStr (snd (coHomRedGr 20 ℤ/2 X))
    module C = AbGroupStr (snd B.Total)
    open IsGroupHom
    pull : AbGroupHom H (coHomRedGr 20 ℤ/2 X)
    pull = coHomHom∙ 20 x
    send : B.Total .fst → coHomRed 20 ℤ/2 X
    send u = fst pull (fst (fst chart) u)
    origin : send C.0g ≡ A.0g
    origin = cong (fst pull) (pres1 (snd chart)) ∙ pres1 (snd pull)
    basis : (i : S.D.Index) (b : _) → send (B.basis i .fst b) ≡ A.0g
    basis i false = cong send (pres1 (snd (B.basis i))) ∙ origin
    basis i true = W.cover (fst i) (G.in-degree-sound 20 (fst i) (snd i)) _ (generator i)
    all : (v : B.Total .fst) → send v ≡ A.0g
    all = DS.DS-Ind-Prop.f _ _ _ _ (λ _ → ST.squash₂ _ _) origin basis
      λ {a} {b} p q → cong (fst pull) (pres· (snd chart) a b)
        ∙ pres· (snd pull) _ _ ∙ cong₂ A._+_ p q ∙ A.+IdL A.0g
