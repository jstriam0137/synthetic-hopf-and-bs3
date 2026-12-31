{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenTailInjection where

-- The ν* quadruple uses one of two degree-64 observations at
-- filtration four. The remaining two possible kernels are detected
-- one layer up by the iterated doubles above κν.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms

private module BinaryLayerQuotient where
  -- A visible class used up by a connecting homomorphism cuts
  -- the image capacity of the layer by two. With four coordinates
  -- available as labels, the boundary has only one possible nonzero value.
  open import Cubical.Data.Nat using (ℕ; suc; zero; _·_)
  open import Cubical.Data.Nat.Order using (_≤_; ≤-·-cancelˡ; ≤-·ʳ; zero-≤; suc-≤-suc)
  open import Cubical.Data.Fin.Base using (Fin; fzero; fone)
  open import Cubical.Data.Fin.Properties using (pigeonhole; isPropFin1)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
  import Cubical.Data.Empty as Empty
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import StemThree.FiniteFamilyBound using (ImageBound)
  open import BinarySeparation using (Coordinates; Split)
  open IsGroupHom

  module At {G A : Group₀} (δ : GroupHom G A) (z : fst G) (nz : ¬ (z ≡ GroupStr.1g (snd G)))
      (zero-z : isInKer δ z) where
    private
      module G = GroupStr (snd G)
      module A = GroupStr (snd A)
      family : Fin 2 → fst G
      family (0 , _) = G.1g
      family (1 , _) = z
      family (suc (suc _) , ())
      killed : (i : Fin 2) → isInKer δ (family i)
      killed (0 , _) = pres1 (snd δ)
      killed (1 , _) = zero-z
      killed (suc (suc _) , ())
      enough : (r : ℕ) (u : Fin 2 → Fin r) → ¬ (u fone ≡ u fzero) → 2 ≤ r
      enough zero u _ = Empty.rec (snd (u fzero))
      enough (suc zero) u p = Empty.rec (p (isPropFin1 _ _))
      enough (suc (suc r)) u p = suc-≤-suc (suc-≤-suc zero-≤)

    abstract
      halve : (n : ℕ) → Coordinates (2 · n) G →
        Σ[ v ∈ ℕ ] (v ≤ n) × ImageBound v (fst δ)
      halve n capacity = result (capacity δ family killed)
        where
        result : Split (2 · n) δ family → Σ[ v ∈ ℕ ] (v ≤ n) × ImageBound v (fst δ)
        result (r , v , t , (u , f) , image) = v ,
          ≤-·-cancelˡ {k = 1} {m = v} {n = n} (subst (2 · v ≤_) t
            (≤-·ʳ {k = v} (enough r u λ h → nz (f fone fzero h)))) , image

    module Exact {B : Group₀} (p : GroupHom A B)
        (exact : (x : fst A) → isInKer p x → isInIm δ x) where
      private
        module Pair (a b : fst G) where
          u : Fin 3 → fst G
          u (0 , _) = G.1g
          u (1 , _) = a
          u (2 , _) = b
          u (suc (suc (suc _)) , ())

          Few = isInKer δ a ⊎ (isInKer δ b ⊎ (fst δ a ≡ fst δ b))
          collide : (i j : Fin 3) → ¬ (i ≡ j) → fst δ (u i) ≡ fst δ (u j) → Few
          collide (0 , _) (0 , _) h _ = Empty.rec (h refl)
          collide (0 , _) (1 , _) _ q = inl (sym q ∙ pres1 (snd δ))
          collide (0 , _) (2 , _) _ q = inr (inl (sym q ∙ pres1 (snd δ)))
          collide (1 , _) (0 , _) _ q = inl (q ∙ pres1 (snd δ))
          collide (1 , _) (1 , _) h _ = Empty.rec (h refl)
          collide (1 , _) (2 , _) _ q = inr (inr q)
          collide (2 , _) (0 , _) _ q = inr (inl (q ∙ pres1 (snd δ)))
          collide (2 , _) (1 , _) _ q = inr (inr (sym q))
          collide (2 , _) (2 , _) h _ = Empty.rec (h refl)
          collide (suc (suc (suc _)) , ()) _ _ _
          collide _ (suc (suc (suc _)) , ()) _ _

          small : Coordinates 4 G → T.∥ Few ∥₁
          small c = let v , bound , image = halve 2 c in T.map (λ { (q , f) →
            let i , j , different , e = pigeonhole {m = v} {n = 3} (suc-≤-suc bound) q
            in collide i j different (f i j e) }) (image 3 u)

      Few : fst A → fst A → Type₀
      Few x y = (x ≡ A.1g) ⊎ ((y ≡ A.1g) ⊎ (x ≡ y))

      abstract
        small : Coordinates 4 G → (x y : fst A) → isInKer p x → isInKer p y → T.∥ Few x y ∥₁
        small c x y r t = T.rec2 T.squash₁ (λ { (a , h) (b , k) →
          subst2 (λ i j → T.∥ Few i j ∥₁) h k (Pair.small a b c) }) (exact x r) (exact y t)

import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π')
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import StableProfiles
open import StableTower
import StableTimeline

import SmallKernel
import DetectedKernel
import LayerOrder
import KappaNuAxis
import SixteenKernel
import NuStarDoubles
import BinaryCoordinate
import AdamsDoubleReadout as Read
open ST using (∣_∣₂)
open IsGroupHom

module Over (t : T₁₂) where
  open StableTimeline.Over t using
    (t₄; t₃; X₄; o₄; module B₄; module D₄; module B₅; X₆; o₆; module B₆; module D₆;
     X₇; o₇; module B₇; module D₇; o₈; module B₈; module D₈; o₉; h₂; h₁)
  open KappaNuAxis.Over t public using (f₁; f₂; f₃; f₄; f₅; mono₄)
  module A = SixteenKernel.Over t

  f₆ = compGroupHom (B₅.proj 62) f₅
  f₇ = compGroupHom (B₆.proj 62) f₆
  f₈ = compGroupHom (B₇.proj 62) f₇
  f₉ = compGroupHom (B₈.proj 62) f₈

  private
    module N = NuStarDoubles.Over t using (a₄; hit₃; step₃)
    module L₄ = BinaryCoordinate.On 63 P4 41 X₄ o₄ (o₄ (6 , tt)) (D₄.null (6 , tt)) using (next; r)
    module L₆ = BinaryCoordinate.On 62 P6 39 X₆ o₆ (o₆ (6 , tt)) (D₆.null (6 , tt)) using (next; r)
    module L₇ = BinaryCoordinate.On 62 P7 38 X₇ o₇ (o₇ (4 , tt)) (D₇.null (4 , tt)) using (next)
    module Q = DetectedKernel.At (B₄.proj 62) (B₅.proj 62) L₆.r using (Witness; cancel)

    boundary = D₄.F.B→fib 62
    observe = D₄.F.A→B 63

    abstract
      nonzero : (x : π' 64 X₄) → ¬ isInKer L₄.r x → ¬ isInKer observe x
      nonzero x live z = live (T.rec (ST.squash₂ _ _) (λ { (v , q) →
        cong (fst L₄.r) (sym q) ∙ L₄.next v }) (D₄.F.Ker-A→B⊂Im-fib→A 63 x z))

      hit₄ : Read.At.Hit 62 X₄ N.a₄
      hit₄ = T.rec T.squash₁ (λ { (u , nz) → T.map
        (λ { (v , hit , _) → v , hit }) (N.step₃ u nz) }) N.hit₃

      small : SmallKernel.For.Small (B₄.proj 62)
      small x y r s = T.rec T.squash₁ (λ { (v , hit) →
        BinaryLayerQuotient.At.Exact.small boundary (fst observe ∣ v ∣₂)
          (nonzero ∣ v ∣₂ hit) (D₄.F.Im-A→B⊂Ker-B→fib 62 _ T.∣ ∣ v ∣₂ , refl ∣₁)
          (B₄.proj 62) (D₄.F.Ker-fib→A⊂Im-B→fib 62) (LayerOrder.At.bound P4 41 63) x y r s })
        hit₄

      witness : A.Source → Q.Witness
      witness = T.rec T.squash₁ λ { (u , nz , e) → T.map
        (λ { (v , hit , q) → ∣ v ∣₂ , cong (fst (B₄.proj 62)) q ∙ e , hit }) (A.D.step₅ u nz) }

      cancel : A.Source → (x : π' 63 X₇) → isInKer f₇ x → isInKer (B₅.proj 62) (fst (B₆.proj 62) x)
      cancel s x z = Q.cancel small A.D.invisible₆ (witness s) _ (mono₄ _ z) (L₆.next x)

  abstract
    mono₈ : A.Source → isInjective f₈
    mono₈ s x z = D₇.vacant 62 tt x (D₆.vacant 62 tt _ (A.cancel s _ (cancel s _ z) (L₇.next x)))

    mono₉ : A.Source → isInjective f₉
    mono₉ s x z = D₈.vacant 62 tt x (mono₈ s _ z)
