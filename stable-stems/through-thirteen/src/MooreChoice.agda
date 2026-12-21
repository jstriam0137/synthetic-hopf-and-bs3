{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreChoice where

-- The two inner maps have specified homotopy classes. Package a
-- nullhomotopy of their composite with the representatives, then
-- forget the representatives by taking components of the whole system.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv; invEq)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop; ≡-×)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import LowMooreSource using (K; ν′; module Eight)
open import LowMooreAdjoint using (s)
open import LowMooreAttach using (Extension)
open import MooreAttaching using (attaching; presentations; computes; module Presentation)
open import MooreCoextension using (suspended)
open import SuspendedEtaChain using (η₃)
open import NineDetector using (Choice; two)
import ComponentEvaluation
import MooreNull

private
  module Reps {X : Type₀} (x : ST.∥ X ∥₂) where
    Rep = Σ[ u ∈ X ] ∣ u ∣₂ ≡ x
    connected : (p q : Rep) → T.∥ p ≡ q ∥₁
    connected (u , a) (v , b) = T.map (Σ≡Prop (λ _ → ST.squash₂ _ _))
      (Iso.fun ST.PathIdTrunc₀Iso (a ∙ sym b))

    exists : T.∥ Rep ∥₁
    exists = ST.elim {A = X} {B = λ y → T.∥ Σ[ u ∈ X ] ∣ u ∣₂ ≡ y ∥₁}
      (λ _ → isProp→isSet T.squash₁) (λ u → T.∣ u , refl ∣₁) x

  module U = Reps attaching
  module V = Reps suspended

Representatives = U.Rep × V.Rep

RightNull : Representatives → Type₀
RightNull ((t , _) , (w , _)) = t ∘∙ w ≡ const∙ _ _

-- The only unresolved datum is a component of this space of
-- nullhomotopies. There is no requirement to choose actual maps.
Classes = ST.∥ Σ Representatives RightNull ∥₂

private
  extend : U.Rep → Extension η₃ ν′
  Extension.t (extend (t , p)) = t
  Extension.restrict (extend (t , p)) = T.rec (ST.squash₂ _ _) (λ d →
    cong (ST.map (_∘∙ s Eight.bottom)) (p ∙ computes d)
      ∙ Extension.restrict (Presentation.attach d)) presentations
  Extension.left (extend (t , p)) = T.rec (ST.squash₂ _ _) (λ d →
    cong (ST.map (λ f → η₃ ∘∙ s f)) (p ∙ computes d)
      ∙ Extension.left (Presentation.attach d)) presentations
  Extension.right (extend (t , p)) v = T.rec (ST.squash₂ _ _) (λ d →
    cong (ST.map (_∘∙ s v)) (p ∙ computes d)
      ∙ Extension.right (Presentation.attach d) v) presentations

  module Read (x : Representatives) = MooreNull.At (extend (fst x)) (fst (snd x)) (snd (snd x))
  module Family = ComponentEvaluation.Family RightNull MooreNull.setChoice Read.value Read.bij
    (T.map2 _,_ U.exists V.exists)
    (λ x y → T.map2 ≡-× (U.connected (fst x) (fst y)) (V.connected (snd x) (snd y)))

equivalence : Classes ≃ Choice
equivalence = Family.equivalence

classification : T.∥ Fin 2 ≃ Classes ∥₁
classification = T.map (λ e → compEquiv e (invEquiv equivalence)) two

choose : Classes → Choice
choose = fst equivalence

recover : Choice → Classes
recover = invEq equivalence
