{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourthColumn where

-- The cofiber of J₃(S⁴) → ΩS⁵ is cyclic in degree sixteen
-- and has zero cohomology in degree seventeen. The integral fourth
-- word class reads the first assertion even with arbitrary coefficients.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (_≃_; equiv-proof; invEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.ZCohomology.Base using (coHomK-ptd)
open import HopfKernel.AttachmentKernel using (post-surjective; post-injective)
open import SyntheticGeometry.ConnectedCover using (truncation-unit-connected)
open import SyntheticGeometry.Cellular.EMRecognition using (connected-truncated-model)
open import CellObstruction using (Null)
open import SuspendedClasses using (pointed)
open import JamesSixteenCoefficient using (fourth)
open import JamesSixteen using (module Classes16)
open import CubicFirst using (module Domain)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
import WordSixteen
open ST using (∣_∣₂)

private
  S = S₊∙ 16
  K = coHomK-ptd 16
  L = typ (Ω (S₊∙ 5))

module Quotient {A : Type₀} (r : A → L) (c : isConnectedFun 16 r)
    (dim : Dim.Dimension ℓ-zero 12 A) where
  module Q = WordSixteen.Quotient r c dim
  X = P.cofib∙ r
  connected : isConnected 17 (typ X)
  connected = isConnectedCofib 15 {f = r} c

  private
    module Compare {Z : Type₀} (cz : isConnected 17 Z) (f g : typ X → Z)
        (e : (z : L) → f (P.inr z) ≡ g (P.inr z)) where
      Face = f (P.inl tt) ≡ g (P.inl tt)
      match : A → Face → Type₀
      match a p = PathP (λ i → f (P.push a i) ≡ g (P.push a i)) p (e (r a))
      patch : (p : Face) → ((a : A) → match a p) → (x : typ X) → f x ≡ g x
      patch p l (P.inl _) = p
      patch p l (P.inr z) = e z
      patch p l (P.push a i) = l a i

      agrees : T.∥ ((x : typ X) → f x ≡ g x) ∥₁
      agrees = T.rec T.squash₁ (λ p → T.map (patch p)
        (dim (λ a → match a p) (λ a → isConnectedSubtr 13 2
          (isConnectedPathP 15 (isConnectedPath 16 cz _ _) _ _))))
        (Dim.inhabited (isConnectedSubtr 1 15 (isConnectedPath 16 cz _ _)))

    Y = Tr.hLevelTrunc∙ 18 X
    t : X →∙ Y
    t = Tr.∣_∣ₕ , refl
    cy : isConnected 17 (typ Y)
    cy = isOfHLevelRespectEquiv 0 (isoToEquiv (Tr.truncOfTruncIso 17 1)) connected
    abstract
      model : Σ[ G ∈ AbGroup ℓ-zero ] (EM∙ G 16 ≃∙ Y)
      model = connected-truncated-model 14 Y cy (Tr.isOfHLevelTrunc 18)
    p = fst (snd model)
    s : S →∙ K
    s = Tr.∣_∣ₕ , refl

    abstract
      factor : T.∥ Σ[ u ∈ (K →∙ Y) ] ((z : L) → fst u (fourth z) ≡ fst t (P.inr z)) ∥₁
      factor = T.map (λ l → ((fst e ∘ fst (fst coord)) , cong (fst e) (snd (fst coord)) ∙ snd (snd model)) ,
        λ z → cong (fst e) (funExt⁻ l z) ∙ secEq e (fst t (P.inr z)))
        (Iso.fun ST.PathIdTrunc₀Iso (snd coord))
        where
        e : EM (fst model) 16 ≃ typ Y
        e = fst (snd model)
        v : L → EM (fst model) 16
        v = invEq e ∘ fst t ∘ P.inr
        coord : Σ[ k ∈ (coHomK-ptd 16 →∙ EM∙ (fst model) 16) ]
          ∣ fst k ∘ fourth ∣₂ ≡ ∣ v ∣₂
        coord = fst (equiv-proof (Classes16.lower (fst model)) ∣ v ∣₂)

      get : (u : K →∙ Y) → T.∥ Σ[ w ∈ (S →∙ X) ] ∣ t ∘∙ w ∣₂ ≡ ∣ u ∘∙ s ∣₂ ∥₁
      get u = T.rec T.squash₁ (λ { (v , e) → repr v e })
        (post-surjective 15 t (isConnectedFunSubtr 17 1 _ (truncation-unit-connected 18)) ∣ u ∘∙ s ∣₂)
        where
        repr : (v : π' 16 X) → fst (π'∘∙Hom 15 t) v ≡ ∣ u ∘∙ s ∣₂ →
          T.∥ Σ[ w ∈ (S →∙ X) ] ∣ t ∘∙ w ∣₂ ≡ ∣ u ∘∙ s ∣₂ ∥₁
        repr = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁)) λ w q → T.∣ w , q ∣₁

    module At (q : X →∙ K) (u : K →∙ Y) (e : (x : typ X) → fst u (fst q x) ≡ fst t x)
      (w : S →∙ X) (m : ∣ t ∘∙ w ∣₂ ≡ ∣ u ∘∙ s ∣₂) where
      h = π'∘∙Hom 15 t
      abstract
        projects : (z : π' 16 S) →
          fst h (fst (π'∘∙Hom 15 w) z) ≡ fst (π'∘∙Hom 15 u) (fst (π'∘∙Hom 15 s) z)
        projects = ST.elim (λ _ → ST.isSetPathImplicit) λ v →
          cong ∣_∣₂ (sym (∘∙-assoc t w v)) ∙ cong (ST.map (_∘∙ v)) m ∙ cong ∣_∣₂ (∘∙-assoc u s v)

        reads : (x : π' 16 X) → fst (π'∘∙Hom 15 u) (fst (π'∘∙Hom 15 q) x) ≡ fst h x
        reads = ST.elim (λ _ → ST.isSetPathImplicit) λ v →
          pointed (isConnectedSubtr 3 14 cy) (u ∘∙ (q ∘∙ v)) (t ∘∙ v) (funExt λ z → e (fst v z))

        onto : isSurjective (π'∘∙Hom 15 w)
        onto x = T.map (λ { (v , r) → v , isInjective→isMono h
          (post-injective 15 t (truncation-unit-connected 18)) {x = fst (π'∘∙Hom 15 w) v} {y = x}
          (projects v ∙ cong (fst (π'∘∙Hom 15 u)) r ∙ reads x) })
          (post-surjective 15 s (isConnectedFunSubtr 17 1 _ (truncation-unit-connected 18))
            (fst (π'∘∙Hom 15 q) x))

  abstract
    cyclic : T.∥ Σ[ w ∈ (S →∙ X) ] isSurjective (π'∘∙Hom 15 w) ∥₁
    cyclic = T.rec2 T.squash₁ (λ { n (u , l) → let q = Q.With.q n in
      T.rec T.squash₁ (λ e → T.map (λ { (w , m) → w , At.onto q u e w m }) (get u))
        (Compare.agrees cy (fst u ∘ fst q) (fst t) l) }) Q.exists factor

    gap : (D : AbGroup ℓ-zero) (f : typ X → EM D 17) → Null f
    gap D f = T.rec T.squash₁ (λ p → T.map (λ e → f (pt X) , funExt e)
      (Compare.agrees (isConnectedSubtr 17 1 (isConnectedEM {G' = D} 17)) f (λ _ → f (pt X))
        (funExt⁻ p))) (Iso.fun ST.PathIdTrunc₀Iso (isContr→isProp (Domain.On.away D 4 0 2 refl)
          ∣ f ∘ P.inr ∣₂ ∣ (λ _ → f (pt X)) ∣₂))
