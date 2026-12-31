{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RelativeThreeCellDifference where

-- Compare lifts into the relative fibre. Subtract the lifts there
-- and descend through the ordinary Adams stage, keeping the difference
-- as a class in the relative fibre and on the two relevant spheres.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open IsGroupHom
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import HopfInvariantOne.Geometry.FiniteEMConnectivity using (finite-product-connected)
open import HopfInvariantOne.Geometry.DeloopConnectivity using (connected-sigma)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
open import StableProfiles using (P3)
open import ThreeCellNormalized using (D)
open import SuspendedClasses using (pointed)
open import TwentyRelativeSquare using (Spots; module L)
open import TwentyRelativeDomain using (module I)
import TwentyRelativeInclusion
import TwentyFoldRead
import ThreeCellDifference
open ST using (∣_∣₂)

private
  abstract
    layer : isConnected 41 (typ L.L)
    layer = finite-product-connected 41 (λ i → typ (L.factors i))
      (λ i → isConnectedSubtr' _ 41 (isConnectedEM {G' = ℤ/2} (1 + L.m i)))

    top : isConnected 40 (typ I.Z)
    top = isConnectedSubtr 40 24 (isConnectedKn 62)

    test : isConnected 40 (typ (fiber∙ (Sq⁺∙ 60 4)))
    test = connected-sigma 40 (isConnectedSubtr 40 21 (isConnectedEM {G' = ℤ/2} 60))
      (λ a → isConnectedPath 40 (isConnectedSubtr 41 24 (isConnectedEM {G' = ℤ/2} 64))
        (fst (Sq⁺∙ 60 4) a) _)

module On (l : Bool) (X : Pointed₀) (o : Spots P3 X) (c : isConnected 44 (typ X)) where
  open TwentyRelativeInclusion.On l X o public using (module C; module G; φ)
  open TwentyFoldRead.On l X o public using (read)

  private
    abstract
      connected : isConnected 40 (typ C.next)
      connected = connected-sigma 40 (isConnectedSubtr 40 4 (C.connected c))
        (λ a → isConnectedPath 40 layer (fst C.F.q a) _)

  j = C.p ∘∙ C.projection
  q = C.q ∘∙ C.projection

  Lifts : (D →∙ C.next) → Type₀
  Lifts δ = T.∥ Σ[ y ∈ (D →∙ G.next) ] ∣ φ ∘∙ y ∣₂ ≡ ∣ δ ∣₂ ∥₁

  Descent = (δ : D →∙ C.next) → ∣ read ∘∙ δ ∣₂ ≡ ∣ const∙ _ _ ∣₂ →
      ∣ C.q ∘∙ (C.projection ∘∙ δ) ∣₂ ≡ ∣ const∙ _ _ ∣₂ → Lifts δ

  module Pair (v w : D →∙ C.next) where
    module A = ThreeCellDifference.At C.next connected v w
    module Edge = ThreeCellDifference.At X (isConnectedSubtr 40 4 c) (j ∘∙ v) (j ∘∙ w)
      using (module Effect)

    record Data : Type₀ where
      field
        δ : D →∙ C.next
        diff : A.Difference δ
        first : ∣ read ∘∙ δ ∣₂ ≡ ∣ const∙ _ _ ∣₂
        second : ∣ C.q ∘∙ (C.projection ∘∙ δ) ∣₂ ≡ ∣ const∙ _ _ ∣₂
        y : D →∙ G.next
        path : ∣ φ ∘∙ y ∣₂ ≡ ∣ δ ∣₂

    module Given (folded : ∣ read ∘∙ v ∣₂ ≡ ∣ read ∘∙ w ∣₂)
      (equal : ∣ C.q ∘∙ (C.projection ∘∙ v) ∣₂ ≡ ∣ C.q ∘∙ (C.projection ∘∙ w) ∣₂) where
      private
        module At (δ : D →∙ C.next) (p : A.Difference δ) where
          module E = A.Effect δ p using (null)

          abstract
            first : ∣ read ∘∙ δ ∣₂ ≡ ∣ const∙ _ _ ∣₂
            first = E.null test read folded

            second : ∣ C.q ∘∙ (C.projection ∘∙ δ) ∣₂ ≡ ∣ const∙ _ _ ∣₂
            second = cong ∣_∣₂ (sym (∘∙-assoc C.q C.projection δ)) ∙ E.null top q
              (cong ∣_∣₂ (∘∙-assoc C.q C.projection v) ∙ equal
                ∙ cong ∣_∣₂ (sym (∘∙-assoc C.q C.projection w)))

          assemble : Lifts δ → T.∥ Data ∥₁
          assemble = T.map (λ { (y , r) → record
            { δ = δ ; diff = p ; first = first ; second = second ; y = y ; path = r } })

      abstract
        obtain : Descent → T.∥ Data ∥₁
        obtain descent = T.rec T.squash₁ (λ { (δ , p) →
          At.assemble δ p (descent δ (At.first δ p) (At.second δ p)) }) A.exists

    module Result (a : Data) where
      open Data a
      private
        module E = A.Effect δ diff using (post)
        module M = Edge.Effect (j ∘∙ δ) (E.post (isConnectedSubtr 40 4 c) j) using (after; after-bottom)

        abstract
          same : ∣ G.projection ∘∙ y ∣₂ ≡ ∣ j ∘∙ δ ∣₂
          same = pointed (isConnectedSubtr 3 41 c) _ _ refl ∙ cong (ST.map (j ∘∙_)) path

          compare : (n : ℕ) (u : π' (suc n) D) →
            fst (π'∘∙Hom n G.projection) (fst (π'∘∙Hom n y) u) ≡ fst (π'∘∙Hom n (j ∘∙ δ)) u
          compare n = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
            cong ∣_∣₂ (sym (∘∙-assoc G.projection y u)) ∙ cong (ST.map (_∘∙ u)) same

        module H = GroupStr (snd (π'Gr 59 X))
        module K = GroupStr (snd (π'Gr 65 X))

      abstract
        bottom : (x : π' 60 D) → fst (π'∘∙Hom 59 G.projection) (fst (π'∘∙Hom 59 y) x) ≡
          fst (π'∘∙Hom 59 (j ∘∙ v)) x H.· H.inv (fst (π'∘∙Hom 59 (j ∘∙ w)) x)
        bottom x = compare 59 x ∙ M.after-bottom x

        after : (x : π' 66 D) → fst (π'∘∙Hom 65 G.projection) (fst (π'∘∙Hom 65 y) x) ≡
          fst (π'∘∙Hom 65 (j ∘∙ v)) x K.· K.inv (fst (π'∘∙Hom 65 (j ∘∙ w)) x)
        after x = compare 65 x ∙ M.after x

      -- Project the difference through any homomorphism in the two
      -- degrees. The images of the two arguments can be given before
      -- lifting across the relative coordinates.
      module Images (b b′ : D →∙ X) (p : j ∘∙ v ≡ b) (p′ : j ∘∙ w ≡ b′) where
        private
          module Send (n : ℕ) (u : π' (suc n) D) {U : Group₀} (f : GroupHom (π'Gr n X) U) where
            module B = GroupStr (snd (π'Gr n X))
            module V = GroupStr (snd U)
            post = λ (d : D →∙ X) → fst (π'∘∙Hom n d) u
            z = fst (π'∘∙Hom n G.projection) (fst (π'∘∙Hom n y) u)

            abstract
              difference : z ≡ post (j ∘∙ v) B.· B.inv (post (j ∘∙ w)) →
                fst f z ≡ fst f (post b) V.· V.inv (fst f (post b′))
              difference e = cong (fst f) (e ∙ cong₂ B._·_ (cong post p) (cong B.inv (cong post p′)))
                ∙ pres· (snd f) (post b) (B.inv (post b′))
                ∙ cong (fst f (post b) V.·_) (presinv (snd f) (post b′))

        module Through {U V : Group₀} (f : GroupHom (π'Gr 59 X) U) (g : GroupHom (π'Gr 65 X) V) where
          private
            module U′ = GroupStr (snd U)
            module V′ = GroupStr (snd V)

          abstract
            together : (x : π' 60 D) → fst f (fst (π'∘∙Hom 59 b) x) ≡ fst f (fst (π'∘∙Hom 59 b′) x) →
              fst f (fst (π'∘∙Hom 59 G.projection) (fst (π'∘∙Hom 59 y) x)) ≡ U′.1g
            together x t = Send.difference 59 x f (bottom x)
              ∙ cong (U′._· U′.inv (fst f (fst (π'∘∙Hom 59 b′) x))) t ∙ U′.·InvR _

            difference : (x : π' 66 D) →
              fst g (fst (π'∘∙Hom 65 G.projection) (fst (π'∘∙Hom 65 y) x)) ≡
              fst g (fst (π'∘∙Hom 65 b) x) V′.· V′.inv (fst g (fst (π'∘∙Hom 65 b′) x))
            difference x = Send.difference 65 x g (after x)
