{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ResidualColumn where

-- Read the bottom three rows of a word graph from the ordinary
-- graph map and the two maps representing a primitive column.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma using (ΣPathP)
import Cubical.HITs.PropositionalTruncation as T
open import RelativePaths using (Second; module Twice)

private module RelativeSquare where
  -- Comparing fibres by looking only at the two bottom exceptional
  -- columns. The maps of left and right terms can have arbitrarily
  -- different higher homotopy groups. These groups cancel from the
  -- calculation when the bottom arrow is an equivalence on second loops.
  open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToIsEquiv)
  open import Cubical.Functions.Embedding using (isEmbedding; isEquiv→isEmbedding)
  open import Cubical.Functions.Surjection using (isSurjection; isEmbedding×isSurjection→isEquiv)
  import Cubical.HITs.SetTruncation as S

  module On {A X Y : Type₀} (P : A → Type₀) (l : A → X)
    (f : X → Y) (y : Y) (v : (a : A) → P a → f (l a) ≡ y) where
    map : Σ A P → fiber f y
    map (a , p) = l a , v a p

    module Bound (onto : isSurjection l)
      (lifted : (a b : A) → isEquiv (λ (s : a ≡ b) → S.∣ cong l s ∣₂))
      (base : (a : A) → isEquiv (λ (p : P a) → S.∣ v a p ∣₂))
      (next : Second f) where
      private
        L : (a b : A) → (a ≡ b) ≃ S.∥ l a ≡ l b ∥₂
        L a b = _ , lifted a b
        V : (a : A) → P a ≃ S.∥ f (l a) ≡ y ∥₂
        V a = _ , base a
        module N = Twice f next using (inject)

        set : (a : A) → isSet (P a)
        set a = isOfHLevelRespectEquiv 2 (invEquiv (V a)) S.squash₂

        abstract
          surj : isSurjection map
          surj (x , q) = T.rec T.squash₁ (λ { (a , e) →
            J (λ u _ → (t : f u ≡ y) → T.∥ fiber map (u , t) ∥₁)
              (hit a) e q }) (onto x)
            where
            hit : (a : A) (p : f (l a) ≡ y) → T.∥ fiber map (l a , p) ∥₁
            hit a p = T.map (λ t → (a , invEq (V a) S.∣ p ∣₂) , ΣPathP (refl , t))
              (Iso.fun S.PathIdTrunc₀Iso (secEq (V a) S.∣ p ∣₂))

          vertical : (a : A) (p q : P a) (w : map (a , p) ≡ map (a , q)) →
            S.∣ refl ∣₂ ≡ S.∣ cong fst w ∣₂ → p ≡ q
          vertical a p q w t = T.rec (set a p q) (λ r →
            invEq (_ , isEquiv→isEmbedding (base a) p q)
              (cong S.∣_∣₂ (subst (λ s → PathP (λ i → f (s i) ≡ y) (v a p) (v a q))
                (sym r) (λ i → snd (w i))))) (Iso.fun S.PathIdTrunc₀Iso t)

          along : (a b : A) (p : P a) (q : P b) (s : a ≡ b)
            (w : map (a , p) ≡ map (b , q)) →
            S.∣ cong l s ∣₂ ≡ S.∣ cong fst w ∣₂ → PathP (λ i → P (s i)) p q
          along a b p q s = J (λ b r → (q : P b) (w : map (a , p) ≡ map (b , q)) →
              S.∣ cong l r ∣₂ ≡ S.∣ cong fst w ∣₂ → PathP (λ i → P (r i)) p q)
            (vertical a p) s q

        module At (a b : A) (p : P a) (q : P b) where
          D = Path (Σ A P) (a , p) (b , q)
          C = map (a , p) ≡ map (b , q)
          step : C → D
          step w = ΣPathP (invEq (L a b) S.∣ cong fst w ∣₂ ,
            along a b p q _ w (secEq (L a b) S.∣ cong fst w ∣₂))

          abstract
            embed : isEquiv (cong {x = a , p} {y = b , q} map)
            embed = isoToIsEquiv (iso (cong map) step
              (λ w → N.inject _ w (secEq (L a b) S.∣ cong fst w ∣₂))
              (λ r → λ i j → retEq (L a b) (cong fst r) i j , face r i j))
              where
              face : (r : D) → PathP (λ i →
                PathP (λ j → P (retEq (L a b) (cong fst r) i j)) p q)
                (λ j → snd (step (cong map r) j)) (λ j → snd (r j))
              face r = isProp→PathP (λ i → isOfHLevelPathP' 1 (set b) _ _) _ _

      abstract
        equivalence : isEquiv map
        equivalence = isEmbedding×isSurjection→isEquiv
          ((λ { (a , p) (b , q) → At.embed a b p q }) , surj)

open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Foundations.Path using (compPathlEquiv; compPathrEquiv)
open import Cubical.HITs.Susp using (Susp∙; north; ΩSuspAdjointIso; toSuspPointed)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Functions.Surjection using (isSurjection)
import BasedLoopHomotopy
import GraphTrace
import ResidualCode

open import WordGraph using (base; ins; edge)
open import ColumnShift

module For (X : Pointed₀) (c : isConnected 5 (typ (Ω (Susp∙ (typ (Susp∙ (typ X))))))) where
  module A = GraphTrace.On X c
  open A using (B; S; R; c₃)
  private module H = WordGraph.For S c₃ using (module At; Q; graph)
  module PullGraph = Pull north (fst H.graph)

  module At (Z : Pointed₀) where
    module G = H.At Z
    module P = G.P
    module W = G.W
    X₀ = λ (_ : typ B) → const∙ R Z
    zero : P.pack X₀ ≡ const∙ _ _
    fst (zero i) base = pt Z
    fst (zero i) (ins b x) = pt Z
    fst (zero i) (edge b j) = pt Z
    snd (zero i) = refl

    abstract
      detect : isEquiv W.compare → isEquiv G.pre
      detect e = rCancelIsEquiv G.pre P.pack (subst isEquiv (sym (funExt G.square))
        (snd (compEquiv (W.compare , e) G.out))) P.packing

  module Shift (Z : Pointed₀) where
    open At Z
    abstract
      higher : Connected (typ B → R →∙ Z)
        → isEquiv (H.At.W.compare (Ω (Ω Z))) → Second W.compare
      higher x e = all-two W.compare X₀ x (after-two W.compare G.out _ G.square X₀
        (before-two (P.pack , P.packing) G.pre X₀ _ zero
          (PullGraph.two Z (At.detect (Ω (Ω Z)) e))))

  module With (K : Pointed₀) (μ : K →∙ K) (t : typ B → R →∙ K) (v : B →∙ Ω K)
    (link : A.At.A.W.compare K t ≡ Ω→ μ ∘∙ v) where
    module C = ResidualCode.For.With X c K μ t v link

    private module L = Pull base (fst (H.At.P.pack K t))
    module D = Pull north (fst (Iso.fun ΩSuspAdjointIso v))

    module Natural (Z : Pointed₀) where
      open At Z
      module M = C.Into Z
      module Into = BasedLoopHomotopy.Into Z

      abstract
        input : (a : K →∙ Z) → L.F Z a ≡ P.pack (M.left a)
        fst (input a i) base = snd a i
        fst (input a i) (ins b x) = fst a (fst (t b) x)
        fst (input a i) (edge b j) = compPath-filler (cong (fst a) (snd (t b))) (snd a) i j
        snd (input a i) j = snd a (i ∨ j)

        output : (a : K →∙ Z) → D.F Z a ≡ fst G.out (M.right a)
        output a = ΣPathP (refl , lUnit (snd a))
          ∙ sym (Iso.sec ΩSuspAdjointIso (a ∘∙ y))
          ∙ cong (fst G.out) (Into.based _ _ (funExt λ b →
            Ω→∘ a y (fst (toSuspPointed B) b)
              ∙ cong (fst (Ω→ a)) (cong (λ h → fst h b) (Iso.ret ΩSuspAdjointIso v))))
          where
          y : H.Q →∙ K
          y = Iso.fun ΩSuspAdjointIso v

        left : Component M.left → Component (L.F Z)
        left e = subst Component (sym (funExt input))
          (chain P.pack M.left (by-equiv _ P.packing) e)

        right : Component M.right → Component (D.F Z)
        right e = subst Component (sym (funExt output))
          (chain (fst G.out) M.right (by-equiv _ (snd G.out)) e)

    module Verify (Z : Pointed₀) (c₀ : Connected (K →∙ Z)) (s₀ : isGroupoid (K →∙ Z))
      (x₀ : Connected (typ B → R →∙ Z))
      (i : Component (C.Into.left (Ω Z))) (o : Component (C.Into.right (Ω Z)))
      (regular : isEquiv (H.At.W.compare (Ω (Ω Z)))) where
      open At Z
      module M = C.Into Z
      private module N = Natural Z
      module N' = Natural (Ω Z) using (left; right)
      private module V = RelativeSquare.On M.Q M.left W.compare (const∙ _ _) M.from using (module Bound)

      private
        abstract
          onto : isSurjection M.left
          onto x = T.map (λ q → M.Point , q)
            (Iso.fun ST.PathIdTrunc₀Iso
              (isContr→isProp x₀ ST.∣ M.left M.Point ∣₂ ST.∣ x ∣₂))

          lifted : (a b : M.D) → isEquiv (λ (p : a ≡ b) → ST.∣ cong M.left p ∣₂)
          lifted = all-one M.left M.Point c₀ s₀
            (after-one M.left (P.pack , P.packing) _ N.input M.Point (L.one Z (N'.left i)))

          bottom : (a b : M.D) → isEquiv (λ (p : a ≡ b) → ST.∣ cong M.right p ∣₂)
          bottom = all-one M.right M.Point c₀ s₀
            (after-one M.right G.out _ N.output M.Point (D.one Z (N'.right o)))

          edge-map : (a : M.D) → isEquiv (λ (p : M.Q a) → ST.∣ M.from a p ∣₂)
          edge-map a = subst isEquiv
            (funExt λ p → cong ST.∣_∣₂ (sym (doubleCompPath≡compPath (M.square a) (cong M.right p) M.neutral)))
            (snd (compEquiv (_ , bottom _ M.Point) (ST.map _ , by-equiv _ (snd shift))))
            where
            shift : (M.right (a ∘∙ μ) ≡ M.right M.Point) ≃ (W.compare (M.left a) ≡ const∙ _ _)
            shift = compEquiv (compPathrEquiv M.neutral) (compPathlEquiv (M.square a))

          step : Second W.compare
          step = Shift.higher Z x₀ regular

      abstract
        small : isGroupoid M.G.C
        small = Twice.small W.compare step (const∙ _ _)

        equivalence : isEquiv M.code
        equivalence = V.Bound.equivalence onto lifted edge-map step
