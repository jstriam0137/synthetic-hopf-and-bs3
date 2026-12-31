{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SixteenBinary where

-- Only two binary axes remain. One is represented by a member of
-- ⟨σ,2σ,η⟩ whose η-product is independent of κν. The other
-- is the nonzero image of the seventh stage.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'-comm)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom)
open import StemThree.FiniteFamilyBound using (Bound; isPropBound)
open import EighthClassification using (Klein)
open import DyadicPowers using (module Op)
open import TowerEstimate using (Separated)
open import CyclicDyadicPair using (Independent; module Pair)
open import StableTower
open import EtaStarStable using (X; InBracket; by-eta)
open import KappaNuSphere using (κν)
import KappaNuStable as K
import SixteenEstimate
import SixteenSurvival
import SixteenSource
import StableTimeline
open ST using (∣_∣₂)
open IsGroupHom

Separated₁₆ = Separated (idGroupHom {G = X})
Period = (x : fst X) → InBracket x → Op.twice X x ≡ Op.1g X
Mark : fst X → Type
Mark x = InBracket x × (¬ isInKer by-eta x) × (¬ (fst by-eta x ≡ κν))

module Over (t : T₁₂) where
  open StableTimeline.Over t using (X₇)
  open SixteenEstimate.Over t using (f₂; f₇)
  open SixteenSource.Over t
  open SixteenSurvival.Over t using (module L; mono; period; first; separate)

  High : fst X → Type
  High y = T.∥ Σ[ v ∈ π' 62 X₇ ] (¬ isInKer L.L₇.r v) × (fst f₇ v ≡ y) ∥₁

  abstract
    bound : Separated₁₆ → Bound 4 (fst X)
    bound sep = SixteenEstimate.Over.bound t sep missing

    high : (v : π' 62 X₇) → ¬ isInKer L.L₇.r v → ¬ isInKer f₇ v
    high v nz h = nz (cong (fst L.L₇.r) (mono source product missing v h) ∙ pres1 (snd L.L₇.r))

    pair : Separated₁₆ → Period →
      T.∥ Σ[ x ∈ fst X ] Σ[ y ∈ fst X ] Mark x × High y × Independent X 0 0 x y ∥₁
    pair sep order = T.map2 (λ { (v , nz , m) (w , hit) →
      fst f₂ ∣ v ∣₂ , fst f₇ ∣ w ∣₂ , (m , K.Over.distinct t v nz) ,
      T.∣ ∣ w ∣₂ , hit , refl ∣₁ , order _ m , period sep ∣ w ∣₂ ,
      first ∣ v ∣₂ nz , high ∣ w ∣₂ hit , separate ∣ v ∣₂ nz ∣ w ∣₂ }) E.represent L.hit

Late : fst X → Type
Late y = T.∥ Σ[ t ∈ T₁₂ ] Over.High t y ∥₁
Marked = Σ[ e ∈ GroupEquiv Klein X ] Mark (fst (fst e) ((1 , tt) , (0 , tt))) ×
  Late (fst (fst e) ((0 , tt) , (1 , tt)))

abstract
  bound : Separated₁₆ → Bound 4 (fst X)
  bound sep = T.rec (isPropBound _ _) (λ t → Over.bound t sep) exists₁₂

private
  module Model = Pair 0 0 0 0 refl refl using (module With)
  module At (x y : fst X) (sep : Independent X 0 0 x y) where
    module A = Model.With X (π'-comm 60 {A = S₊∙ 46}) x y sep using (chart; first; second)
    abstract
      point : Bound 4 (fst X) → Mark x → Late y → Marked
      point h v w = A.chart h , subst Mark (sym A.first) v , subst Late (sym A.second) w

abstract
  marked : Separated₁₆ → Period → T.∥ Marked ∥₁
  marked sep order = T.rec T.squash₁ (λ t → T.map
    (λ { (x , y , a , b , p) → At.point x y p (bound sep) a T.∣ t , b ∣₁ })
    (Over.pair t sep order)) exists₁₂
