{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CyclicMooreTop where

-- A cyclic bottom in dimension 22 with the two following homotopy
-- groups zero. If degree-25 cohomology vanishes, a single sphere
-- S²² covers π₂₅. We do not need a chart of that group.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; isSurjective)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import StemSeven.TorsionTransfer using (inverse)
open import RelativeMultiple using (Killed)
open import CellObstruction using (Null)
open import TripleCriterion using (higher)
import MooreCyclic
import MooreOddNext
import RelativeGapCover
import CyclicMooreComparison as Moore
open Moore using (M)
open IsGroupHom using (pres1)

Covers : Pointed₀ → Type₀
Covers G = T.∥ Σ[ v ∈ (S₊∙ 22 →∙ G) ] isSurjective (π'∘∙Hom 24 v) ∥₁

module At (one : Killed 2 (π'Gr 22 (S₊∙ 22))) (two : Killed 2 (π'Gr 23 (S₊∙ 22))) where
  private
    module A = MooreCyclic.Model 20 3
    module X = MooreOddNext.At 20 2 (20 , refl) (19 , refl) (20 , refl) (19 , refl)
      (inverse 2 3 1 1 refl) using (zero)
    module V = A.At 22 (18 , refl) (17 , refl) (18 , refl) (17 , refl) using (cover)

    abstract
      same : T.∥ A.g ≡ Moore.P.degree ∥₁
      same = Iso.fun S.PathIdTrunc₀Iso (A.U.suspended ∙ sym Moore.P.mark)

      next : isContr (π' 23 M)
      next = T.rec isPropIsContr (λ p →
        subst (λ u → isContr (π' 23 (P.cofib∙ (fst u)))) p
          (1π' 23 , λ x → sym (X.zero one x))) same

      bottom : Covers M
      bottom = T.rec T.squash₁ (λ p →
        subst (λ u → Covers (P.cofib∙ (fst u))) p
          T.∣ _ , V.cover 2 (inverse 3 2 2 1 refl) two ∣₁) same

  module On (G : Pointed₀) (c : isConnected 23 (typ G))
    (chart : T.∥ GroupEquiv (ℤGroup/ 3) (π'Gr 21 G) ∥₁)
    (low : isContr (π' 23 G)) (high : isContr (π' 24 G))
    (vanish : (B : AbGroup ℓ-zero) (f : typ G → EM B 25) → Null f) where
    private
      module By (h : M →∙ G) (ch : isConnectedFun 24 (fst h)) where
        module L = π'LES h
        abstract
          gap : isContr (π' 23 L.fib)
          gap = 1π' 23 , λ x → T.rec (S.squash₂ _ _) (λ { (v , t) →
            sym (pres1 (snd (L.B→fib 22))) ∙ cong (fst (L.B→fib 22)) (isContr→isProp high _ _) ∙ t })
            (L.Ker-fib→A⊂Im-B→fib 22 x (isContr→isProp next _ _))

          raised : isConnectedFun 25 (fst h)
          raised y = Tr.rec isPropIsContr (λ p → subst (λ z → isConnected 25 (fiber (fst h) z)) p
            (higher L.fib 22 (ch (pt G)) gap))
            (fst (isConnectedPath 1 (isConnectedSubtr 2 21 c) (pt G) y))

          onto : isSurjective (π'∘∙Hom 24 h)
          onto = RelativeGapCover.At.onto 20 (isConnectedSubtr 5 18 Moore.connected) h raised vanish

          cover : Covers G
          cover = T.map (λ { (v , p) → h ∘∙ v , λ x → T.rec T.squash₁
            (λ { (y , q) → T.map (λ { (z , r) → z , compare v z ∙ cong (fst (π'∘∙Hom 24 h)) r ∙ q })
              (p y) }) (onto x) }) bottom
            where
            compare : (v : S₊∙ 22 →∙ M) (z : π' 25 (S₊∙ 22)) →
              fst (π'∘∙Hom 24 (h ∘∙ v)) z ≡ fst (π'∘∙Hom 24 h) (fst (π'∘∙Hom 24 v) z)
            compare v = S.elim (λ _ → S.isSetPathImplicit) λ g → cong S.∣_∣₂ (∘∙-assoc h v g)

    abstract
      covers : Covers G
      covers = T.rec T.squash₁ (λ e → T.rec T.squash₁ (λ { (h , p) → By.cover h p })
        (Moore.On.comparison G c e low)) chart
