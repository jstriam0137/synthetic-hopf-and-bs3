{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.MilnorBlockBarEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc) renaming (_+_ to _+ℕ_)
import Cubical.Data.FinData.Base as F
import Cubical.Data.List as L
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom)
import HopfInvariantOne.Algebra.CubicPolynomial as CP
import HopfInvariantOne.Algebra.CosimplicialDifferential as Sum
import HopfInvariantOne.Algebra.MilnorPolynomial as M
import HopfInvariantOne.Algebra.MilnorWordTestSubstitution as Tests
import HopfInvariantOne.Algebra.MilnorWordSubstitution as Word
import HopfInvariantOne.Algebra.MilnorCodegeneracies as Deg
import HopfInvariantOne.Algebra.MilnorCocycle as Face
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorNormalized as Normal
import HopfInvariantOne.Algebra.MilnorConcatenation as Cat
import HopfInvariantOne.Algebra.MilnorNormalizedMultiplication as Mul

module At (R : CommRing ℓ-zero) (two-zero : let open CommRingStr (R .snd) in 1r + 1r ≡ 0r)
  (constants : CommRingHom BoolCR R) (S : Type₀) (values : S → ℕ → R .fst)
  (unit : (s : S) → values s zero ≡ CommRingStr.1r (R .snd)) where
  module B = Tests.At R two-zero constants S values unit
  module A = CommRingStr (R .snd)
  Blocks : ℕ → Type₀
  Blocks q = F.Fin q → L.List S
  module Test {q : ℕ} (bs : Blocks q) = B.Test bs

  merge : ∀ {q} → Blocks q → Face.SlotImage (F.Fin q) → L.List S
  merge bs (Face.singleSlot s) = bs s
  merge bs (Face.splitSlot s t) = bs s L.++ bs t
  pull : ∀ {q} (i : F.Fin (suc (suc q))) → Blocks (suc q) → Blocks q
  pull i bs s = merge bs (Full.placement i s)
  private
    collapse : ∀ {q} (bs : Blocks q) (z : Face.SlotImage (F.Fin q))
      → Word.substituteWord bs (Deg.imageWord z) ≡ merge bs z
    collapse bs (Face.singleSlot s) = L.++-unit-r (bs s)
    collapse bs (Face.splitSlot s t) = cong (bs s L.++_) (L.++-unit-r (bs t))

  module Coface {q : ℕ} (i : F.Fin (suc (suc q))) (bs : Blocks (suc q)) where
    module Eval = Test bs
    module OnFace = Test (pull i bs)
    abstract
      agrees : (x : Full.C q .fst) → Eval.hom .fst (Full.face q i .fst x) ≡ OnFace.hom .fst x
      agrees x = cong (Eval.hom .fst) (Deg.face-is-word q i x)
        ∙ B.From.Substitute.formula bs (Deg.faceWord i) (pull i bs) (λ s → collapse bs (Full.placement i s)) x

  module InsertUnit {q : ℕ} (i : F.Fin (suc q)) (bs : Blocks q) where
    inserted : Blocks (suc q)
    inserted s = Word.substituteWord bs (Deg.deleteWord i s)
    deleted-block : inserted i ≡ L.[]
    deleted-block = cong (Word.substituteWord bs) (Deg.delete-self i)
    abstract
      formula : (x : Full.C (suc q) .fst) → Test.hom inserted .fst x ≡ Test.hom bs .fst (Deg.codegeneracy q i .fst x)
      formula x = sym (B.From.Substitute.formula bs (Deg.deleteWord i) inserted (λ _ → refl) x)
      normalized-zero : (x : Normal.N (suc q) .fst) → Test.hom inserted .fst (x .fst) ≡ A.0r
      normalized-zero x = formula (x .fst) ∙ cong (Test.hom bs .fst) (Normal.normal (suc q) x i)
        ∙ IsCommRingHom.pres0 (Test.hom bs .snd)

  module Product (q t : ℕ) (bs : Blocks (q +ℕ t)) where
    left : Blocks q
    left s = bs (Cat.left q t s)
    right : Blocks t
    right s = bs (Cat.right q t s)
    abstract
      full : (x : Full.C q .fst) (y : Full.C t .fst) → Test.hom bs .fst (Cat.concatenate q t x y)
        ≡ Test.hom left .fst x A.· Test.hom right .fst y
      full x y = IsCommRingHom.pres· (Test.hom bs .snd) _ _
        ∙ cong₂ A._·_ (B.From.Rename.formula bs (Cat.left q t) x) (B.From.Rename.formula bs (Cat.right q t) y)
      normalized : (x : Normal.N q .fst) (y : Normal.N t .fst) → Test.hom bs .fst (Mul.product q t x y .fst)
        ≡ Test.hom left .fst (x .fst) A.· Test.hom right .fst (y .fst)
      normalized x y = full (x .fst) (y .fst)

  module Read (G : AbGroup ℓ-zero) (coefficient : AbGroupHom (CommRing→AbGroup R) G) where
    reader : ∀ {q} → Blocks q → AbGroupHom (Full.A q) G
    reader {q} bs = compGroupHom map coefficient
      where
      map : AbGroupHom (Full.A q) (CommRing→AbGroup R)
      map = Test.hom bs .fst , makeIsGroupHom (IsCommRingHom.pres+ (Test.hom bs .snd))
    abstract
      differential : (q : ℕ) (bs : Blocks (suc q)) (x : Full.C q .fst) → reader bs .fst (Full.d q .fst x)
        ≡ Sum.Summation.sumFin G (suc (suc q)) (λ i → reader (pull i bs) .fst x)
      differential q bs x = Sum.HomSummation.preserves-sum {G = Full.A (suc q)} {H = G} (reader bs) (suc (suc q)) (λ i → Full.face q i .fst x)
        ∙ Sum.Summation.sum-cong G (suc (suc q)) _ _ (λ i → cong (coefficient .fst) (Coface.agrees i bs x))
      normalized : (q : ℕ) (bs : Blocks (suc q)) (x : Normal.N q .fst) → reader bs .fst (Normal.d q .fst x .fst)
        ≡ Sum.Summation.sumFin G (suc (suc q)) (λ i → reader (pull i bs) .fst (x .fst))
      normalized q bs x = differential q bs (x .fst)
