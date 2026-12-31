{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyHalfDetection where

-- The h₀g reading of the triple bracket survives doubling to
-- h₀²g. Retain the representative when projecting to the sphere.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import StableTower
open import DyadicPowers using (module Op)
open import HopfWitnesses using (η₆₁)
open import NuStarNu using (ν₆₂; nu63)
open import KappaNuSquare using (X)
open import TwentyConeRepresentative using (S)
open import TwentyHalfProduct using (κη)
open import VanishingClient using (fourth)
import TodaIndeterminacy
import TodaPostcomposition
import HigherStems.Toda as Toda
import StableTimeline
import KappaNuStable
import KappaEtaToda
import LiftRepresentatives
import EtaNuTopReading
import FourteenDepth
import TwentyDoubles
import AdamsDoubleReadout as Read
open ST using (∣_∣₂)
open IsGroupHom

Witness = Σ[ a ∈ (S₊∙ 61 →∙ S) ] (∣ a ∣₂ ≡ κη) ×
  (Σ[ x ∈ fst X ] Toda.Bracket.Member a η₆₁ ν₆₂ x × (¬ (Op.twice X x ≡ Op.1g X)))

private
  module R = EtaNuTopReading.On η₆₁ ν₆₂ using (module Given; module M)
  abstract
    right : T.∥ R.M.Right ∥₁
    right = Iso.fun ST.PathIdTrunc₀Iso (isContr→isProp (fourth 55) ∣ η₆₁ ∘∙ ν₆₂ ∣₂ (1π' 65))

  module Over (t : T₁₂) where
    open StableTimeline.Over t using (t₅; X₄; o₄; module B₄; module C₄; X₅; o₅; module R₅′; h₁)
    open TwentyHalfProduct.Over t using (module K; down; fold; product)
    module V = KappaEtaToda.Over t using (module Given; a₅)
    module L = C₄.Axis (8 , tt) using (kernel)
    module M = KappaNuSquare.Over t

    abstract
      survives : (v : S₊∙ 66 →∙ X₄) (w : S₊∙ 66 →∙ X₅) → B₄.S.projection ∘∙ w ≡ v →
        Read.At.Reads 64 w V.a₅ → ¬ (Op.twice X ∣ down ∘∙ v ∣₂ ≡ Op.1g X)
      survives v w q nz z = T.rec Empty.isProp⊥ (λ { (u , live , a) → live (M.sees ∣ u ∣₂
        (cong (fst M.f₅) a ∙ pres· (snd M.f₅) ∣ w ∣₂ ∣ w ∣₂
          ∙ cong (Op.twice X) (cong (fst M.f₄) (cong ∣_∣₂ q) ∙ cong ∣_∣₂ (sym (fold v))) ∙ z)) })
        (TwentyDoubles.Over.step₅ t w nz)

    module Given (s : K.A.Product) where
      open K.Given s using (g; module J; left; obstruction)
      module B = V.Given s using (module W; vanishes)
      module N = TodaPostcomposition.Along down g (down ∘∙ g) refl η₆₁ ν₆₂ using (post)
      module I = TodaIndeterminacy.Spheres (down ∘∙ g) η₆₁ ν₆₂ using (agree)

      abstract
        found : (l : J.Left) (r : J.Right) → T.∥ Witness ∥₁
        found l r = T.rec T.squash₁ (λ { (v , z) → T.map
          (λ { ((w , a) , _) → down ∘∙ g , product s , ∣ down ∘∙ b ∣₂ ,
            transport (I.agree ∣ down ∘∙ b ∣₂) (N.post l r) ,
            survives b w a (R.Given.reads o₄ g nu63 (o₅ (8 , tt)) (R₅′.incidence (snd t₅) (8 , tt))
              l r w (a ∙ cong (J.extension l ∘∙_) (B.W.same r)) (obstruction l)) })
          (LiftRepresentatives.Along.realize 65 B₄.S.projection b v z) })
          (L.kernel tt (J.value l r) (B.vanishes l r))
          where
          b : S₊∙ 66 →∙ X₄
          b = J.extension l ∘∙ J.coextension r

        obtain : T.∥ Witness ∥₁
        obtain = T.rec2 T.squash₁ found left right

    abstract
      exists : T.∥ Witness ∥₁
      exists = T.rec T.squash₁ Given.obtain (K.A.lift-product (FourteenDepth.Over.hit t KappaNuStable.odd))

abstract
  exists : T.∥ Witness ∥₁
  exists = T.rec T.squash₁ Over.exists exists₁₂
