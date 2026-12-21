{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourthGap where

-- The fourth James cell controls the comparison J₃ → ΩS⁵
-- in degree 17. Both kernel and cokernel have exponent two.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms using (isInIm; IsGroupHom; isInKer; isSurjective)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import CellObstruction using (Null; pointed)
open import StemSeven.Cyclic120 using (module Chart)
open import StableStems.ClassicalLow using (first)
open import HopfKernel.AttachmentKernel using (post-injective; post-surjective)
open import SyntheticGeometry.ConnectedCover using (truncation-unit-connected)
open import SyntheticGeometry.Cellular.EMRecognition using (connected-truncated-model)
open import TripleCriterion using (higher)
open import Cubical.Homotopy.Loopspace using (Ω)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
import ConeEdge
import FourthColumn
open IsGroupHom
open ST using (∣_∣₂)


open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import CubicFirst using (module Domain)
open import SecondStem using (second-stem)
import TwelfthThirdKernel as Prev


open import Cubical.Algebra.Group.Morphisms using (isInjective)
open import Cubical.Data.Sum.Base using (inl; inr)
import SphereDichotomy
module For (A : Pointed₀) (r : A →∙ Ω (S₊∙ 5)) (c : isConnectedFun 16 (fst r))
    (dim : Dim.Dimension ℓ-zero 12 (typ A)) where
  module Old = Prev.For A r c dim
  module Q = Old.Q
  X = Q.X
  L = typ (Ω (S₊∙ 5))
  H = π'Gr 17 X

  private
    module Compare {Z : Type₀} (cz : isConnected 17 Z) (f g : typ X → Z)
        (e : (z : L) → f (P.inr z) ≡ g (P.inr z)) where
      Face = f (P.inl tt) ≡ g (P.inl tt)
      match : typ A → Face → Type₀
      match a p = PathP (λ i → f (P.push a i) ≡ g (P.push a i)) p (e (fst r a))
      patch : (p : Face) → ((a : typ A) → match a p) → (x : typ X) → f x ≡ g x
      patch p l (P.inl _) = p
      patch p l (P.inr z) = e z
      patch p l (P.push a i) = l a i

      agrees : T.∥ ((x : typ X) → f x ≡ g x) ∥₁
      agrees = T.rec T.squash₁ (λ p → T.map (patch p)
        (dim (λ a → match a p) (λ a → isConnectedSubtr 13 2
          (isConnectedPathP 15 (isConnectedPath 16 cz _ _) _ _))))
        (Dim.inhabited (isConnectedSubtr 1 15 (isConnectedPath 16 cz _ _)))

    gap : (D : AbGroup ℓ-zero) (f : typ X → EM D 18) → Null f
    gap D f = T.rec T.squash₁ (λ p → T.map (λ e → f (pt X) , funExt e)
      (Compare.agrees (isConnectedSubtr 17 2 (isConnectedEM {G' = D} 18)) f (λ _ → f (pt X))
        (funExt⁻ p))) (Iso.fun ST.PathIdTrunc₀Iso (isContr→isProp (Domain.On.away D 4 1 1 refl)
          ∣ f ∘ P.inr ∣₂ ∣ (λ _ → f (pt X)) ∣₂))

  module Zero (small : isContr (π' 16 X)) where
    connected : isConnected 18 (typ X)
    connected = higher X 15 Q.connected small

    Y = Tr.hLevelTrunc∙ 19 X
    t : X →∙ Y
    t = Tr.∣_∣ₕ , refl
    cy : isConnected 18 (typ Y)
    cy = isOfHLevelRespectEquiv 0 (isoToEquiv (Tr.truncOfTruncIso 18 1)) connected
    model = connected-truncated-model 15 Y cy (Tr.isOfHLevelTrunc 19)
    p = fst (snd model)

    abstract
      vanishing : Null (fst (t))
      vanishing = T.map (λ { (z , l) → fst p z , funExt λ a →
        sym (secEq p _) ∙ cong (fst p) (funExt⁻ l a) })
        (Q.gap (fst model) (invEq p ∘ fst (t)))

      kernel : (x : π' 17 X) → x ≡ 1π' 17
      kernel = ST.elim (λ _ → ST.isSetPathImplicit) λ v →
        post-injective 16 t (truncation-unit-connected 19) _ (pointed (t ∘∙ v)
          (T.map (λ { (z , l) → z , cong (_∘ fst v) l }) vanishing))


  module Empty (small : isContr (π' 16 X)) where
    connected : isConnected 19 (typ X)
    connected = higher X 16 (Zero.connected small)
      (1π' 17 , λ x → sym (Zero.kernel small x))

    Y = Tr.hLevelTrunc∙ 20 X
    t : X →∙ Y
    t = Tr.∣_∣ₕ , refl
    cy : isConnected 19 (typ Y)
    cy = isOfHLevelRespectEquiv 0 (isoToEquiv (Tr.truncOfTruncIso 19 1)) connected
    model = connected-truncated-model 16 Y cy (Tr.isOfHLevelTrunc 20)
    p = fst (snd model)

    abstract
      vanishing : Null (fst (t))
      vanishing = T.map (λ { (z , l) → fst p z , funExt λ a →
        sym (secEq p _) ∙ cong (fst p) (funExt⁻ l a) })
        (gap (fst model) (invEq p ∘ fst (t)))

      kernel : (x : fst H) → x ≡ 1π' 18
      kernel = ST.elim (λ _ → ST.isSetPathImplicit) λ v →
        post-injective 17 t (truncation-unit-connected 20) _ (pointed (t ∘∙ v)
          (T.map (λ { (z , l) → z , cong (_∘ fst v) l }) vanishing))


  module Attach (w : S₊∙ 16 →∙ X) (onto : isSurjective (π'∘∙Hom 15 w))
      (inj : isInjective (π'∘∙Hom 15 w)) where
    module V = Old.Attach w onto
    module C = V.C
    module Initial = C.In 15 (14 , refl)
    module Exact = C.In 17 (12 , refl)

    connected : isConnected 19 (typ C.Y)
    connected = higher C.Y 16 V.connected (1π' 17 , λ y → T.rec (ST.squash₂ _ _)
      (λ { (v , t) → sym (V.kernel v) ∙ t })
      (Initial.lifts inj y))

    Y = Tr.hLevelTrunc∙ 20 C.Y
    t : C.Y →∙ Y
    t = Tr.∣_∣ₕ , refl
    cy : isConnected 19 (typ Y)
    cy = isOfHLevelRespectEquiv 0 (isoToEquiv (Tr.truncOfTruncIso 19 1)) connected
    model = connected-truncated-model 16 Y cy (Tr.isOfHLevelTrunc 20)
    p = fst (snd model)
    post = π'∘∙Hom 17 w

    abstract
      vanishing : Null (fst (t ∘∙ C.j))
      vanishing = T.map (λ { (z , l) → fst p z , funExt λ a →
        sym (secEq p _) ∙ cong (fst p) (funExt⁻ l a) })
        (gap (fst model) (invEq p ∘ fst (t ∘∙ C.j)))

      kernel : (x : fst H) → isInKer (π'∘∙Hom 17 C.j) x
      kernel = ST.elim (λ _ → ST.isSetPathImplicit) λ v →
        post-injective 17 t (truncation-unit-connected 20) _ (pointed (t ∘∙ (C.j ∘∙ v))
          (T.map (λ { (z , l) → z , cong (_∘ fst v) l }) vanishing))

      bound : (x : fst H) → pos 2 ℤ[ H ]· x ≡ 1π' 18
      bound x = T.rec (ST.squash₂ _ _) (λ { (a , t) → cong (pos 2 ℤ[ H ]·_) (sym t)
        ∙ sym (homPresℤ· post a (pos 2)) ∙ cong (fst post) (Chart.period 1 _ (second-stem 12) a)
        ∙ pres1 (snd post) }) (Exact.exact _ (kernel x))


  module Test (w : S₊∙ 16 →∙ X) (onto : isSurjective (π'∘∙Hom 15 w))
      (n : Q.Q.Null) where
    module V = Q.Q.With n
    abstract
      bound : (x : fst H) → pos 2 ℤ[ H ]· x ≡ 1π' 18
      bound x with SphereDichotomy.At.Read.dichotomy 15 V.q V.detect w onto
      ... | inl c = cong (pos 2 ℤ[ H ]·_) (Empty.kernel c x) ∙ rUnitℤ· H (pos 2)
      ... | inr i = Attach.bound w onto i x

  module Next = Old.Edge.In 16 (1 , refl)
  abstract
    bound : (x : fst H) → pos 2 ℤ[ H ]· x ≡ 1π' 18
    bound x = T.rec2 (ST.squash₂ _ _) (λ { (w , a) n → Test.bound w a n x }) Q.cyclic Q.Q.exists

    two : (x : π' 17 A) → isInKer (π'∘∙Hom 16 r) x → pos 2 ℤ[ π'Gr 16 A ]· x ≡ 1π' 17
    two = Next.reflect (0 , refl) 2 bound

    doubled : (x : π' 17 (Ω (S₊∙ 5))) →
      isInIm (π'∘∙Hom 16 r) (pos 2 ℤ[ π'Gr 16 (Ω (S₊∙ 5)) ]· x)
    doubled x = Next.exact _ (homPresℤ· (Old.Edge.L.A→B 16) x (pos 2) ∙ Old.high _)

open import TwelfthFiniteJames using (dim-three)
import StemSeven.JamesFinite as F
open For F.three F.read-three F.read-three-connected dim-three public using (two; doubled)
