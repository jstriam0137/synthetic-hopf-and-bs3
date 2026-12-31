{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TodaExtension where

-- A specified Toda member and the extension–coextension comparison.

module Specified where
  -- A specified left nullhomotopy determines an actual bracket member
  -- once postcomposition kills the ambiguity of the right nullhomotopy.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Nat using (ℕ; suc)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'; 1π')
  open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom)
  import TodaIndeterminacy
  import TodaFixedImage

  module At {m n : ℕ} {C D : Pointed₀} (f : C →∙ D)
    (g : S₊∙ (suc n) →∙ C) (h : S₊∙ (suc m) →∙ S₊∙ (suc n)) where
    module A = TodaFixedImage.At f g h
    module B = TodaIndeterminacy.Spheres f g h
    module For (kill : (v : S₊∙ (suc (suc m)) →∙ C) → ST.∣ f ∘∙ v ∣₂ ≡ 1π' _)
      (left : B.K.LeftNull) (right : T.∥ B.K.RightNull ∥₁) where
      private module Choice = A.For (idGroupHom {G = π'Gr (suc m) D}) kill left right

      value : π' (suc (suc m)) D
      value = Choice.image

      abstract
        specified : (r : B.K.RightNull) → B.Triple.value left r ≡ value
        specified r = B.compare left r ∙ sym (Choice.computes r)

        member : B.Triple.InBracket value
        member = T.map (λ r → left , r , specified r) right

module Reading where
  -- The two uses of a nullhomotopy fg = 0 agree after reversing the
  -- suspension coordinate. In particular any class detecting the extension
  -- after inclusion detects the coextension itself.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
  open import Cubical.Foundations.GroupoidLaws using (symDistr)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Nat using (ℕ; suc)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.HITs.Susp using (north; south; merid)
  import Cubical.HITs.Pushout as P
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Algebra.AbGroup.Base using (AbGroup)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
  open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
  import Toda
  open ST using (∣_∣₂)

  module At {ℓ m n : ℕ} {D : Pointed₀} (f : S₊∙ (suc ℓ) →∙ D)
    (g : S₊∙ (suc m) →∙ S₊∙ (suc ℓ)) (h : S₊∙ (suc n) →∙ S₊∙ (suc m))
    (q : f ∘∙ g ≡ const∙ _ _) where
    module A = PointedArrow f
    module L = Toda.Triple A.quotient f g
    module R = Toda.Triple f g h
    w = R.extension q
    z = L.coextension q
    j = A.quotient

    private
      C = S₊∙ (suc (suc m))
      turn : typ C → typ C
      turn north = south
      turn south = north
      turn (merid x i) = merid x (~ i)

      combine : {Y : Type} {a b c : Y} (p : a ≡ b) (r : b ≡ c) →
        PathP (λ i → c ≡ p (~ i)) (sym r) (sym (p ∙ r))
      combine p r = compPath-filler (sym r) (sym p) ▷ sym (symDistr p r)

    abstract
      square : (x : typ R.C) → fst j (fst w x) ≡ fst z (turn (fst R.projection x))
      square (P.inl tt) = refl
      square (P.inr x) = sym (P.push x)
      square (P.push x i) k = combine (P.push (fst g x))
        (cong (fst j) (cong (λ u → fst u x) q)) k i

      detect : (G : AbGroup ℓ-zero) (d : ℕ) (a : A.Cofiber →∙ EM∙ G d) →
        ¬ (∣ a ∘∙ (j ∘∙ w) ∣₂ ≡ 0ₕ∙ d) → ¬ (∣ a ∘∙ z ∣₂ ≡ 0ₕ∙ d)
      detect G d a nz p = nz (T.rec (ST.squash₂ _ _) (λ t →
        cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM d) (funExt λ x →
          cong (fst a) (square x) ∙ cong (λ u → fst u (turn (fst R.projection x))) t)))
        (Iso.fun ST.PathIdTrunc₀Iso p))
