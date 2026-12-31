{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EtaDoubleNull where

-- Chosen nullhomotopies on both sides of η at every level
-- beginning with η₃. They specify extensions and coextensions
-- over a mod-two Moore space without any selection of paths.

open import Cubical.Foundations.Prelude

private module HopfReflection where
  -- Reflecting the meridians of the target of the complex Hopf
  -- map gives the same map up to a specified free homotopy.
  -- The two circle factors are odd, so their join swap preserves
  -- the orientation. After conjugating the first factor the labels
  -- on the meridians are symmetric in the two variables.
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Foundations.HLevels using (isOfHLevelPathP')
  open import Cubical.Data.Nat using (isSetℕ; +-comm)
  open import Cubical.HITs.S1 using (S¹; base; loop; _·_; invLooper; isGroupoidS¹; isPropFamS¹)
  open import Cubical.HITs.Sn
  open import Cubical.HITs.Sn.Multiplication
  open import Cubical.HITs.Join using (join; inl; inr; push; join-commFun)
  open import Cubical.HITs.Susp using (north; south; merid)
  open import Cubical.Homotopy.Hopf using (module S¹Hopf)
  open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)

  private
    unit : (a : S¹) → a ≡ a · base
    unit base = refl
    unit (loop i) = refl

    edge : (x : S¹) → Type₀
    edge x = PathP (λ i → loop i · x ≡ x · loop i) (unit x) (unit x)
    cell : (x : S¹) → edge x
    cell base i = refl
    cell (loop j) = isPropFamS¹ edge (λ a → isOfHLevelPathP' 1 (isGroupoidS¹ _ _) _ _)
      (λ i → refl) j

    comm : (x y : S¹) → x · y ≡ y · x
    comm base y = unit y
    comm (loop i) y = cell y i

    J₁ = join S¹ S¹
    to = join→Sphere 1 1
    e = IsoSphereJoin 1 1
    h : J₁ → S₊ 2
    h (inl a) = north
    h (inr b) = south
    h (push a b i) = merid (a · b) i
    flip : J₁ → J₁
    flip (inl a) = inl (invLooper a)
    flip (inr b) = inr b
    flip (push a b i) = push (invLooper a) b i

    abstract
      switch : (x y : S¹) → y ⌣S x ≡ invSphere (x ⌣S y)
      switch x y = comm⌣S {n = 1} {m = 1} y x
        ∙ cong (λ p → subst S₊ p (invSphere (x ⌣S y))) (isSetℕ 2 2 (+-comm 1 1) refl)
        ∙ transportRefl _

      swap : (z : J₁) → to (join-commFun z) ≡ to z
      swap (inl a) = refl
      swap (inr b) = refl
      swap (push a b i) j = (cong (λ u → sym (σS u)) (switch a b)
        ∙ cong sym (σ-invSphere 1 (a ⌣S b))) j i

      fixed : (z : J₁) → z ≡ join-commFun z
      fixed z = sym (Iso.ret e z) ∙ cong (Iso.inv e) (sym (swap z)) ∙ Iso.ret e _

      exchange : (z : J₁) → h (join-commFun z) ≡ invSphere (h z)
      exchange (inl a) = refl
      exchange (inr b) = refl
      exchange (push a b i) j = merid (comm b a j) (~ i)

      compare : (z : J₁) → fst (S¹Hopf.JoinS¹S¹→TotalHopf z) ≡ h (flip z)
      compare (inl a) = refl
      compare (inr b) = refl
      compare (push a b i) = refl

  abstract
    reflect : (x : S₊ 3) → fst HopfMap x ≡ invSphere (fst HopfMap x)
    reflect x = let z = Iso.inv e x in
      compare z ∙ cong h (fixed (flip z)) ∙ exchange (flip z) ∙ cong invSphere (sym (compare z))

private module ReflectedSuspension where
  -- A specified free homotopy to the target reflection suffices.
  -- Each suspension converts it to a pointed inverse homotopy.
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit; rCancel; lUnit)
  open import Cubical.Data.Nat.Base using (ℕ; suc)
  open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; invSphere; invSphere'; invSphere'≡; σS; σ-invSphere)
  open import Cubical.HITs.Susp using (north; south; merid)
  open import Cubical.Homotopy.Group.Base using (-Π; ∙Π; ∙Π-rUnit; ∙Π-rCancel; ∙Π∘∙)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import HigherStems.ScalarComposition using (degree)
  import StemSeven.EtaPre as Pre

  module At {m n : ℕ} (f : S₊∙ (suc m) →∙ S₊∙ (suc n)) where
    module N = Pre.With f
    g = suspMap m f
    private
      abstract
        natural : (x : S₊ (suc m)) → cong (fst N.straight) (σS x) ≡ σS (fst f x)
        natural x = cong-∙ (fst N.straight) (merid x) (sym (merid (ptSn _)))
          ∙ cong (λ z → merid (fst f x) ∙ sym (merid z)) (snd f)

        reverse : (u : S₊ (suc n)) → sym (σS u) ≡ cong invSphere' (σS u)
        reverse u = rUnit _ ∙ cong (sym (σS u) ∙_) (sym (rCancel (merid (ptSn _))))
          ∙ sym (cong-∙ invSphere' (merid u) (sym (merid (ptSn _))))

        square : ∙Π (idfun∙ _) (idfun∙ _) ∘∙ N.straight ≡ ∙Π N.straight N.straight
        square i .fst north = north
        square i .fst south = north
        square i .fst (merid a j) =
          let p = cong (λ z → refl ∙∙ z ∙∙ refl) (sym (natural a))
          in cong₂ _∙_ p p i j
        square i .snd = lUnit refl (~ i)

    module Fixed (h : (x : S₊ (suc m)) → fst f x ≡ invSphere (fst f x)) where
      private
        abstract
          edge : (x : S₊ (suc m)) → σS (fst f x) ≡ sym (σS (fst f x))
          edge x = cong σS (h x) ∙ σ-invSphere n (fst f x)

          compare : g ≡ -Π N.straight
          compare i .fst north = north
          compare i .fst south = north
          compare i .fst (merid a j) = (edge a ∙ cong sym (sym (natural a))) i j
          compare i .snd = refl

          reflected : (x : S₊ (suc (suc m))) → fst g x ≡ invSphere' (fst g x)
          reflected north = refl
          reflected south = refl
          reflected (merid a i) j = (edge a ∙ reverse (fst f a)) j i

      abstract
        again : (x : S₊ (suc (suc m))) → fst g x ≡ invSphere (fst g x)
        again x = reflected x ∙ invSphere'≡ _

        negative : g ≡ -Π g
        negative = compare ∙ cong -Π N.to-normal

        double : ∙Π g g ≡ const∙ _ _
        double = cong (∙Π g) negative ∙ ∙Π-rCancel g

        source : g ∘∙ degree (suc m) 2 ≡ const∙ _ _
        source = cong (g ∘∙_) (cong (∙Π (idfun∙ _)) (∙Π-rUnit (idfun∙ _)))
          ∙ ∙Π∘∙ (suc m) (idfun∙ _) (idfun∙ _) g
          ∙ cong₂ ∙Π (∘∙-idʳ g) (∘∙-idʳ g) ∙ double

        target : degree (suc n) 2 ∘∙ g ≡ const∙ _ _
        target = cong₂ _∘∙_ (cong (∙Π (idfun∙ _)) (∙Π-rUnit (idfun∙ _))) (sym N.to-normal)
          ∙ square ∙ cong₂ ∙Π N.to-normal N.to-normal ∙ double

open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc; zero; _+_)
open import Cubical.HITs.Sn using (S₊; invSphere)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import StableStems.Range using (module Stem)
open import SuspendedEtaChain using (η₃)
open import HigherStems.ScalarComposition using (degree)

module R = ReflectedSuspension

private
  module A = Stem 1
  η = A.suspend η₃
  module Initial = R.At.Fixed HopfMap HopfReflection.reflect

abstract
  reflected : (k : ℕ) (x : S₊ (suc (A.index k))) → fst (η k) x ≡ invSphere (fst (η k) x)
  reflected zero = Initial.again
  reflected (suc k) = R.At.Fixed.again (η k) (reflected k)

  source : (k : ℕ) → η k ∘∙ degree (A.index k) 2 ≡ const∙ _ _
  source zero = Initial.source
  source (suc k) = R.At.Fixed.source (η k) (reflected k)

  target : (k : ℕ) → degree (suc (k + 1)) 2 ∘∙ η k ≡ const∙ _ _
  target zero = Initial.target
  target (suc k) = R.At.Fixed.target (η k) (reflected k)
