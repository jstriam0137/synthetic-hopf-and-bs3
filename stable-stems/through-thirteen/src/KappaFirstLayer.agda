{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module KappaFirstLayer where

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
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import HopfInvariantOne.Geometry.FiniteEMLifting using (finite-choice)
import HopfInvariantOne.Geometry.FiniteEMTower as EM

Gap : Pointed₀ → ℕ → Type₀
Gap X n = (y : H n X) → y ≡ 0ₕ∙ n
Inj : Pointed₀ → ℕ → ℕ → Type₀
Inj X n i = (v : H n X) → SqRed⁺ n i v ≡ 0ₕ∙ (n + i) → v ≡ 0ₕ∙ n
module F (n : ℕ) = Exact.Functor ℤ/2 n
module Seq {X Y : Pointed₀} (f : X →∙ Y) (n : ℕ) = LES.Sequence f ℤ/2 n

abstract
  after : {X : Pointed₀} (k i : ℕ) {y : H k X} → y ≡ 0ₕ∙ k → SqRed⁺ k i y ≡ 0ₕ∙ _
  after k i p = cong (SqRed⁺ k i) p ∙ pres1 (snd (SqRed⁺Hom k i))
  plus-zero : {X : Pointed₀} {k : ℕ} {a b : H k X} → a ≡ 0ₕ∙ k → b ≡ 0ₕ∙ k → A._+_ X k a b ≡ 0ₕ∙ k
  plus-zero {X} {k} p q = cong₂ (A._+_ X k) p q ∙ A.+IdL X k _
  single : {X : Pointed₀} {k : ℕ} {a b c : H k X} → A._+_ X k a (A._+_ X k b c) ≡ 0ₕ∙ k →
    a ≡ 0ₕ∙ k → c ≡ 0ₕ∙ k → b ≡ 0ₕ∙ k
  single {X} {k} {a} {b} {c} p l r = sym (cong₂ (A._+_ X k) l (cong (A._+_ X k b) r)
    ∙ A.+IdL X k _ ∙ A.+IdR X k _) ∙ p
  lower : {X Y : Pointed₀} (f : X →∙ Y) (d : ℕ) → Gap X d →
    (x : H (suc d) (PointedArrow.Cofiber f)) →
    coHomFun∙ (suc d) (PointedArrow.quotient f) x ≡ 0ₕ∙ _ → x ≡ 0ₕ∙ _
  lower f d gap x h = PT.rec (ST.squash₂ _ _) (λ { (v , p) → sym p
    ∙ cong (fst (Seq.connecting f d)) (gap v) ∙ pres1 (snd (Seq.connecting f d)) })
    (Seq.kernel-quotient-image-connecting f d x h)

record Early (X : Pointed₀) : Type₀ where
  field
    g₁₉ : Gap X 19
    g₂₁ : Gap X 21
    g₂₂ : Gap X 22
    g₂₃ : Gap X 23
    g₂₄ : Gap X 24
    g₂₅ : Gap X 25
    g₂₆ : Gap X 26

module Initial {X : Pointed₀} (x : X →∙ K 18) where
  module C = PointedArrow x
  Z = C.Cofiber
  j = C.quotient

  Coordinate : Fin 5 → Type₀
  Coordinate i = Σ[ v ∈ H (e i) Z ] coHomFun∙ (e i) j v ≡ primary i
  Choice = (i : Fin 5) → Coordinate i
  abstract
    exists : Early X → PT.∥ Choice ∥₁
    exists early = finite-choice Coordinate λ i → Exact.Exact.kernel-to-image x ℤ/2 (e i) (primary i) (g i _)
      where
      open Early early
      g : (i : Fin 5) → Gap X (e i)
      g (0 , _) = g₁₉
      g (1 , _) = g₂₁
      g (2 , _) = g₂₂
      g (3 , _) = g₂₄
      g (suc (suc (suc (suc _))) , _) = g₂₆

  module At (l : Choice) where
    z : E.Generators (CohomologySquares Z)
    z i = fst (l i)
    reads = λ (i : Fin 5) → snd (l i)
    module V = Spans.All j z reads
    eval : {k : ℕ} → E.Term k → H k Z
    eval = E.evaluate (CohomologySquares Z) z
    test = λ (i : Fin 8) → eval (Columns.rows i)
    Holds = (i : Fin 8) → test i ≡ 0ₕ∙ (r i)

    private
      bottom : (i : Fin 8) → E.evaluate (CohomologySquares (K 18)) primary (Columns.rows i) ≡ 0ₕ∙ (r i)
      bottom (0 , _) = closesS₂ _ fund
      bottom (1 , _) = closesS₄ _ fund
      bottom (2 , _) = closesS₅ _ fund
      bottom (3 , _) = closesS₇ _ fund
      bottom (4 , _) = closesS₈ _ fund
      bottom (5 , _) = closesS₉ _ fund
      bottom (6 , _) = closesS₁₀ _ fund
      bottom (suc (suc (suc (suc (suc (suc (suc _)))))) , _) = closesS₁₁ _ fund
    abstract
      cycle : (i : Fin 8) → coHomFun∙ (r i) j (test i) ≡ 0ₕ∙ (r i)
      cycle i = E.map-evaluation (pullback j) z (Columns.rows i)
        ∙ E.generators-evaluation (CohomologySquares (K 18)) _ primary reads (Columns.rows i) ∙ bottom i

      represents : PT.∥ Σ[ f ∈ (Z →∙ KappaAxes.Y) ] ((i : Fin 5) → ST.∣ KappaAxes.coordinate i ∘∙ f ∣₂ ≡ z i) ∥₁
      represents = PT.map (λ h → EM.evaluation {L = KappaAxes.first} (λ i → fst (h i)) ,
        λ i → cong ST.∣_∣₂ (ΣPathP (refl , sym (rUnit (snd (fst (h i)))))) ∙ snd (h i))
        (finite-choice (λ i → Σ[ a ∈ (Z →∙ K (e i)) ] ST.∣ a ∣₂ ≡ z i)
          (λ i → representative (e i) (z i)))
        where
        representative : (n : ℕ) (v : H n Z) → PT.∥ Σ[ a ∈ (Z →∙ K n) ] ST.∣ a ∣₂ ≡ v ∥₁
        representative n = ST.elim (λ _ → isProp→isSet PT.squash₁) λ a → PT.∣ a , refl ∣₁

    module Kill (early : Early X) (g₂₈ : Gap X 28) (four : Inj X 27 4)
      (vanish : (a : H 31 (K 18)) → coHomFun∙ 31 x a ≡ 0ₕ∙ 31) where
      open Early early
      abstract
        s₂ : eval S₂ ≡ 0ₕ∙ 20
        s₂ = lower x 19 g₁₉ (eval S₂) (cycle (0 , tt))
        s₄ : eval S₄ ≡ 0ₕ∙ 22
        s₄ = lower x 21 g₂₁ (eval S₄) (cycle (1 , tt))
        s₅ : eval S₅ ≡ 0ₕ∙ 23
        s₅ = lower x 22 g₂₂ (eval S₅) (cycle (2 , tt))
        s₇ : eval S₇ ≡ 0ₕ∙ 25
        s₇ = lower x 24 g₂₄ (eval S₇) (cycle (3 , tt))
        s₈ : eval S₈ ≡ 0ₕ∙ 26
        s₈ = lower x 25 g₂₅ (eval S₈) (cycle (4 , tt))
        s₉ : eval S₉ ≡ 0ₕ∙ 27
        s₉ = lower x 26 g₂₆ (eval S₉) (cycle (5 , tt))
        s₁₁ : eval S₁₁ ≡ 0ₕ∙ 29
        s₁₁ = lower x 28 g₂₈ (eval S₁₁) (cycle (7 , tt))
        closed : SqRed⁺ 28 4 (eval S₁₀) ≡ 0ₕ∙ 32
        closed = single (closesT₁₄ Z z) (after 29 3 s₁₁)
          (plus-zero (after 27 5 s₉) (plus-zero (after 26 6 s₈)
           (plus-zero (after 25 7 s₇) (plus-zero (after 23 9 s₅)
           (plus-zero (after 25 7 (after 22 3 s₄)) (plus-zero (after 20 12 s₂)
           (plus-zero (after 23 9 (after 20 3 s₂)) (after 24 8 (after 20 4 s₂)))))))))

        s₁₀ : eval S₁₀ ≡ 0ₕ∙ 28
        s₁₀ = PT.rec (ST.squash₂ _ _) (λ { (v , p) → sym p ∙ cong (fst (Seq.connecting x 27))
          (four v (Seq.connecting-injective-if-restriction-zero x 31 vanish _
            (sym (Connecting.Sq-connecting x 27 4 v) ∙ cong (SqRed⁺ 28 4) p ∙ closed)))
          ∙ pres1 (snd (Seq.connecting x 27)) })
          (Seq.kernel-quotient-image-connecting x 27 _ (cycle (6 , tt)))

        holds : Holds
        holds (0 , _) = s₂
        holds (1 , _) = s₄
        holds (2 , _) = s₅
        holds (3 , _) = s₇
        holds (4 , _) = s₈
        holds (5 , _) = s₉
        holds (6 , _) = s₁₀
        holds (suc (suc (suc (suc (suc (suc (suc _)))))) , _) = s₁₁
