{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module KappaSecondLayer where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Unit using (tt)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodLayerRealization using (CohomologySquares)
open import LayerWords using (H; module Layer)

open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isSurjective; isInjective)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.SteenrodLayerRealization using (pullback)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom; SqRed⁺-natural; module Connecting)
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
open import LayerWords using (module A)
open import OperationSpan using (K; u; tested; module Data; module Span)
open import KappaResolution
open IsGroupHom

open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Foundations.Isomorphism using (Iso)
import HopfInvariantOne.Geometry.CohomologyConnectingSquare as Square
import KappaAxes
open import KappaPrimarySpan using (fund; primary)
import KappaPrimarySpan as Spans
import KappaTopColumns as Columns
open import KappaFirstLayer
open import HopfInvariantOne.Geometry.FiniteEMLifting using (finite-choice)

-- The degree-18 syzygy forces the tertiary test in degree 11 to
-- vanish whenever the top Sq⁷ image survives both connecting maps.
import StemSeven.TenTools as Tools
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)

record Ladder {X : Pointed₀} (x : X →∙ K 18) : Type₀ where
  field
    early : Early X
    g₂₈ : Gap X 28
    g₃₀ : Gap X 30
    detects : ¬ (SqRed⁺ 18 2 ST.∣ x ∣₂ ≡ 0ₕ∙ 20)
    four : Inj X 27 4
    two : Inj X 31 2
    one : Inj X 33 1
    independent : (a : H 34 (K 18)) (v : H 27 X) →
      coHomFun∙ 34 x a ≡ SqRed⁺ 27 7 v → SqRed⁺ 27 7 v ≡ 0ₕ∙ 34

module Bottom {X : Pointed₀} (x : X →∙ K 18) (D : Ladder x) where
  private
    open Ladder D
    s : H 20 (K 18)
    s = SqRed⁺ 18 2 (u {18})
    P₀ : H 20 (K 18) → Type₀
    P₀ y = PT.∥ (y ≡ 0ₕ∙ 20) ⊎ (y ≡ s) ∥₁
    plus = A._+_ (K 18) 20
    add : {a b : H 20 (K 18)} → P₀ a → P₀ b → P₀ (plus a b)
    add = PT.map2 (λ { (inl p) (inl q) → inl (plus-zero p q)
                     ; (inl p) (inr q) → inr (cong₂ plus p q ∙ A.+IdL (K 18) 20 _)
                     ; (inr p) (inl q) → inr (cong₂ plus p q ∙ A.+IdR (K 18) 20 _)
                     ; (inr p) (inr q) → inl (cong₂ plus p q ∙ Tools.RedGroup.twice (K 18) 20 s) })
    all : (y : H 20 (K 18)) → P₀ y
    all = Span.whole 17 2 (15 , refl) P₀ (λ _ → PT.squash₁) PT.∣ inl refl ∣₁ add
      (tested P₀ s PT.∣ inr refl ∣₁ , tt)
    module O = Layer {1} (λ _ → 27)
    v : O.Term 34
    v = O.square 7 (O.generator (0 , tt))
    w : O.Term 34
    w = O.square 1 (O.square 2 (O.square 4 (O.generator (0 , tt))))
  abstract
    inject : isInjective (coHomHom∙ {G = ℤ/2} 20 x)
    inject y p = PT.rec (ST.squash₂ _ _) (λ { (inl q) → q
      ; (inr q) → Cubical.Data.Empty.rec (detects (sym (SqRed⁺-natural 18 2 x u
        ∙ cong (SqRed⁺ 18 2) (cong ST.∣_∣₂ (∘∙-idʳ x))) ∙ cong (coHomFun∙ 20 x) (sym q) ∙ p)) }) (all y)
    seven : Inj X 27 7
    seven y p = four y (two _ (one _ (O.At.equal X w v (λ { (0 , _) → refl ; (suc _ , ()) }) (λ _ → y) ∙ p)))

module On {X : Pointed₀} (x : X →∙ K 18) (D : Ladder x)
  (l : Initial.Choice x) where
  open Ladder D
  open Early early
  module B = Initial x
  module L = B.At l
  open B using (Z; j)
  module KS = L.Kill early g₂₈ four (Exact.Exact.surjective-quotient-zero-restriction x ℤ/2 31 L.V.onto₃₁)
  open KS public using (holds)
  module With (f : Z →∙ KappaAxes.Y) (mark : (i : Fin 5) →
    ST.∣ KappaAxes.coordinate i ∘∙ f ∣₂ ≡ L.z i) where
    module C = PointedArrow f
    W = C.Cofiber
    module Split = Columns.At j L.z L.reads holds
    module M = Split.On f mark
    coords : E.Generators (CohomologySquares KappaAxes.Y)
    coords i = ST.∣ KappaAxes.coordinate i ∣₂
    Coordinate : Fin 8 → Type₀
    Coordinate i = Σ[ v ∈ H (r i) W ] coHomFun∙ (r i) C.quotient v ≡
      E.evaluate (CohomologySquares KappaAxes.Y) coords (Columns.rows i)
    Choices = (i : Fin 8) → Coordinate i
    abstract
      lifts : PT.∥ Choices ∥₁
      lifts = finite-choice Coordinate λ i → Exact.Exact.kernel-to-image f ℤ/2 (r i) _
        (E.map-evaluation (pullback f) coords (Columns.rows i) ∙
         E.generators-evaluation (CohomologySquares Z) _ L.z mark (Columns.rows i) ∙ holds i)

    private
      read : (i : Fin 5) → coHomFun∙ (e i) (f ∘∙ j) (coords i) ≡ primary i
      read i = sym (F.compose (e i) j f (coords i))
        ∙ cong (coHomFun∙ (e i) j) (mark i) ∙ L.reads i
      module Full = Spans.All (f ∘∙ j) coords read

    module At (h : Choices) where
      y : R.Generators (CohomologySquares W)
      y i = fst (h i)
      eval : {k : ℕ} → R.Term k → H k W
      eval = R.evaluate (CohomologySquares W) y
      private
        seed : R.Generators (CohomologySquares KappaAxes.Y)
        seed i = E.evaluate (CohomologySquares KappaAxes.Y) coords (Columns.rows i)
        cycle : {n : ℕ} (t : R.Term n) →
          R.evaluate (CohomologySquares KappaAxes.Y) seed t ≡ 0ₕ∙ n →
          coHomFun∙ n C.quotient (eval t) ≡ 0ₕ∙ n
        cycle t p = R.map-evaluation (pullback C.quotient) y t
          ∙ R.generators-evaluation (CohomologySquares KappaAxes.Y) _ seed (λ i → snd (h i)) t ∙ p
        d₁ = λ (n : ℕ) → fst (Seq.connecting x n)
        d₂ = λ (n : ℕ) → fst (Seq.connecting f n)
        module Step (n : ℕ) (t : R.Term (suc (suc n)))
          (c : R.evaluate (CohomologySquares KappaAxes.Y) seed t ≡ 0ₕ∙ _)
          (cover : isSurjective (coHomHom∙ {G = ℤ/2} (suc n) (f ∘∙ j))) where
          abstract
            descend : PT.∥ Σ[ v ∈ H n X ] d₂ (suc n) (d₁ n v) ≡ eval t ∥₁
            descend = PT.rec PT.squash₁ (λ { (a , p) → PT.rec PT.squash₁ (λ { (b , q) →
              let h₀ = coHomFun∙ (suc n) f b
                  z₀ = A._+_ Z (suc n) a h₀
                  r₀ = pres· (snd (coHomHom∙ (suc n) j)) a h₀
                      ∙ cong (A._+_ (K 18) (suc n) (coHomFun∙ (suc n) j a))
                        (F.compose (suc n) j f b ∙ q)
                      ∙ Tools.RedGroup.twice (K 18) (suc n) _
              in PT.map (λ { (v , e′) → v , cong (d₂ (suc n)) e′
                ∙ pres· (snd (Seq.connecting f (suc n))) a h₀
                ∙ cong (A._+_ W (suc (suc n)) (d₂ (suc n) a)) (Seq.connecting-restriction-zero f (suc n) b)
                ∙ A.+IdR W (suc (suc n)) _ ∙ p })
                  (Seq.kernel-quotient-image-connecting x n z₀ r₀) }) (cover (coHomFun∙ (suc n) j a)) })
              (Seq.kernel-quotient-image-connecting f (suc n) _ (cycle t c))

            erase : Gap X n → eval t ≡ 0ₕ∙ _
            erase gap = PT.rec (ST.squash₂ _ _) (λ { (v , p) → sym p
              ∙ cong (d₂ (suc n)) (cong (d₁ n) (gap v) ∙ pres1 (snd (Seq.connecting x n)))
              ∙ pres1 (snd (Seq.connecting f (suc n))) }) descend

        abstract
          t₃ : eval T₃ ≡ 0ₕ∙ 21
          t₃ = PT.rec (ST.squash₂ _ _) (λ { (a , p) → sym p ∙ cong (d₂ 20)
            (lower x 19 g₁₉ a (Bottom.inject x D _ (Exact.Exact.composite-zero x ℤ/2 20 a)))
            ∙ pres1 (snd (Seq.connecting f 20)) })
            (Seq.kernel-quotient-image-connecting f 20 _ (cycle T₃ (closesT₃ KappaAxes.Y coords)))
          t₅ : eval T₅ ≡ 0ₕ∙ 23
          t₅ = Step.erase 21 T₅ (closesT₅ KappaAxes.Y coords) Full.onto₂₂ g₂₁
          t₈ : eval T₈ ≡ 0ₕ∙ 26
          t₈ = Step.erase 24 T₈ (closesT₈ KappaAxes.Y coords) Full.onto₂₅ g₂₄
          t₁₄ : eval T₁₄ ≡ 0ₕ∙ 32
          t₁₄ = Step.erase 30 T₁₄ (closesT₁₄ KappaAxes.Y coords) Full.onto₃₁ g₃₀

          upper : (a : H 27 X) (i : ℕ) →
            SqRed⁺ 29 i (d₂ 28 (d₁ 27 a)) ≡ d₂ (28 + i) (d₁ (27 + i) (SqRed⁺ 27 i a))
          upper a i = Connecting.Sq-connecting f 28 i (d₁ 27 a)
            ∙ cong (d₂ (28 + i)) (Connecting.Sq-connecting x 27 i a)

          first : (a : H 27 X) → d₂ 28 (d₁ 27 a) ≡ eval T₁₁ → SqRed⁺ 29 1 (eval T₁₁) ≡ 0ₕ∙ 30
          first a p = cong (SqRed⁺ 29 1) (sym p) ∙ upper a 1
            ∙ cong (d₂ 29) (cong (d₁ 28) (g₂₈ _) ∙ pres1 (snd (Seq.connecting x 28)))
            ∙ pres1 (snd (Seq.connecting f 29))

          last : (a : H 27 X) → d₂ 28 (d₁ 27 a) ≡ eval T₁₁ → d₂ 35 (d₁ 34 (SqRed⁺ 27 7 a)) ≡ 0ₕ∙ 36
          last a p = sym (upper a 7) ∙ cong (SqRed⁺ 29 7) p
            ∙ single (closesU₁₈ W y) (after 33 3 (after 32 1 t₁₄))
            (plus-zero (after 32 4 (after 30 2 (first a p)))
              (plus-zero (after 26 10 t₈) (plus-zero (after 28 8 (after 26 2 t₈))
              (plus-zero (after 23 13 t₅) (plus-zero (after 27 9 (after 23 4 t₅))
              (plus-zero (after 21 15 t₃) (plus-zero (after 23 13 (after 21 2 t₃))
              (plus-zero (after 24 12 (after 21 3 t₃)) (after 25 11 (after 21 4 t₃))))))))))

          strip : (a : H 34 X) → d₂ 35 (d₁ 34 a) ≡ 0ₕ∙ 36 → d₁ 34 a ≡ 0ₕ∙ 35
          strip a p = PT.rec (ST.squash₂ _ _) (λ { (b , t) → sym t ∙ sym (M.splits b)
             ∙ cong (fst Split.S.hom) (cong (coHomFun∙ 35 j) t ∙ Seq.quotient-connecting-zero x 34 a)
             ∙ pres1 (snd Split.S.hom) }) (Seq.kernel-connecting-image-restriction f 35 _ p)

          erase : (a : H 27 X) → d₂ 28 (d₁ 27 a) ≡ eval T₁₁ → a ≡ 0ₕ∙ 27
          erase a p = Bottom.seven x D a (PT.rec (ST.squash₂ _ _)
            (λ { (b , t) → independent b a t })
            (Seq.kernel-connecting-image-restriction x 34 (SqRed⁺ 27 7 a) (strip _ (last a p))))

      abstract
        vanishes : eval T₁₁ ≡ 0ₕ∙ 29
        vanishes = PT.rec (ST.squash₂ _ _) (λ { (a , p) → sym p
          ∙ cong (d₂ 28) (cong (d₁ 27) (erase a p) ∙ pres1 (snd (Seq.connecting x 27)))
          ∙ pres1 (snd (Seq.connecting f 28)) })
          (Step.descend 27 T₁₁ (closesT₁₁ KappaAxes.Y coords) Full.onto₂₈)
