{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NuStarPrecursor where

-- On S¹⁶ shuffle multiplication by 24 from ⟨σ,2σ,ν⟩ across σ.
-- The inner bracket ⟨2σ,ν,24⟩ has an even member since σν = 0.
-- Both indeterminacies vanish after any homomorphism killing
-- twice the σ-multiples of stem eleven.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.Range using (module Stem)
open import StableStems.Third using (third-stem)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import HigherStems.ScalarComposition using (degree; source-degree)
open import HigherStems.SuspendedDegree using (suspended-source-degree)
open import DoubledCone using (module LevelAt)
open import StablePrecomposition using (module StableRight)
open import HopfWitnesses using (σ; ν)
open import SuspensionComposition using (raise; iterate; module Post)
open import ReadSuspensions using (on-map)
import IndexedSuspensions as I
import MarkedNullHopf
import FourteenStable
open import BinaryTowerLES using (V; module Op)
import NineSpectrumShuffle as Shuffle
import Toda
import TodaCoset
import TodaPostcomposition
open ST using (∣_∣₂)
open IsGroupHom

σ₁₆ = raise 14 7 8 σ
σ₂₃ = raise 14 7 15 σ
ν₃₀ = raise 6 3 26 ν
X = V 33 (S₊∙ 16)
Y = V 33 (S₊∙ 23)
a = σ₂₃ ∘∙ LevelAt.two 28
d = degree 32 24
post = π'∘∙Hom 33 σ₁₆
module J = Shuffle.At σ₁₆ a ν₃₀ d
open J.L public using (InBracket)

private
  σ₁₂ = raise 14 7 4 σ
  ν₁₉ = raise 6 3 15 ν
  module A = GroupStr (snd Y)
  module B = GroupStr (snd (Stem.G 7 14))
  module M = Toda.Triple σ₂₃ ν₃₀ d using (value)
  module R = TodaCoset.For a ν₃₀ d
  two = LevelAt.two 21
  e = ∣ idfun∙ (S₊∙ 23) ∣₂
  abstract
    first : σ₂₃ ≡ raise 18 11 11 σ₁₂
    first = I.Maps.unpack 29 22 σ₂₃ (raise 18 11 11 σ₁₂) (I.combine 14 7 4 11 σ)

    second : fst (iterate 21 18 11) ∣ ν₁₉ ∣₂ ≡ ∣ ν₃₀ ∣₂
    second = on-map 21 18 11 ν₁₉ ∙ cong ∣_∣₂ (sym
      (I.Maps.unpack 32 29 ν₃₀ (raise 21 18 11 ν₁₉) (I.combine 6 3 15 11 ν)))

abstract
  null : ∣ σ₂₃ ∘∙ ν₃₀ ∣₂ ≡ Cubical.Homotopy.Group.Base.1π' 33
  null = cong (fst (π'∘∙Hom 32 σ₂₃)) (sym second)
    ∙ cong (λ z → fst (π'∘∙Hom 32 z) (fst (iterate 21 18 11) ∣ ν₁₉ ∣₂)) first
    ∙ sym (Post.natural 21 18 11 σ₁₂ 11 ∣ ν₁₉ ∣₂)
    ∙ cong (fst (iterate 21 11 11)) MarkedNullHopf.full
    ∙ pres1 (snd (iterate 21 11 11))

private
  abstract
    right : T.∥ J.R.Right ∥₁
    right = Iso.fun ST.PathIdTrunc₀Iso (source-degree 32 24 ν₃₀
      ∙ Chart.period 23 (Stem.G 3 25) (third-stem 25) ∣ ν₃₀ ∣₂)

    slide : T.∥ two ∘∙ σ₂₃ ≡ a ∥₁
    slide = Iso.fun ST.PathIdTrunc₀Iso (pres· (snd (StableRight.precompose 7 14 σ₂₃ (S₊∙ 23))) e e
      ∙ cong₂ B._·_ (cong ∣_∣₂ (∘∙-idʳ σ₂₃)) (cong ∣_∣₂ (∘∙-idʳ σ₂₃))
      ∙ cong ∣_∣₂ (sym (LevelAt.double 28 σ₂₃)))

    twice : (x : fst Y) → fst (π'∘∙Hom 33 two) x ≡ Op.twice Y x
    twice = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      pres· (snd (StableRight.precompose 11 10 u (S₊∙ 23))) e e
        ∙ cong₂ A._·_ (cong ∣_∣₂ (∘∙-idʳ u)) (cong ∣_∣₂ (∘∙-idʳ u))

    even : (r : J.R.Right) → T.∥ Σ[ x ∈ fst Y ] J.R.InBracket (Op.twice Y x) ∥₁
    even r = T.map2 (λ p q → M.value q r , subst J.R.InBracket (twice (M.value q r))
      (TodaPostcomposition.Along.post two σ₂₃ a p ν₃₀ d q r))
      slide (Iso.fun ST.PathIdTrunc₀Iso null)

    degree-action : {D : Pointed₀} (x : π' 34 D) →
      ST.map (_∘∙ suspMap 32 d) x ≡ pos 24 ℤ[ V 33 D ]· x
    degree-action = ST.elim (λ _ → ST.isSetPathImplicit) (suspended-source-degree 32 24)

private
  module C = LevelAt.At 28 σ₁₆ σ₂₃ ν₃₀ using (module Suspended; left)
  module L = GroupStr (snd (Stem.G 14 0))
  module H = GroupStr (snd (Stem.G 10 11))
  sq = ∣ σ₁₆ ∘∙ σ₂₃ ∣₂
  by-σ = π'∘∙Hom 32 σ₂₃

abstract
  left-null : T.∥ J.L.Left ∥₁
  left-null = C.left (cong (sq L.·_) (sym (L.·IdR sq)) ∙ FourteenStable.Sphere.twice 0 sq)

  right-null : T.∥ J.L.Right ∥₁
  right-null = Iso.fun ST.PathIdTrunc₀Iso
    (cong ∣_∣₂ (∘∙-assoc σ₂₃ (LevelAt.two 28) ν₃₀)
      ∙ cong (fst by-σ) (C.Suspended.slide (raise 6 3 25 ν) refl)
      ∙ pres· (snd by-σ) ∣ ν₃₀ ∣₂ ∣ ν₃₀ ∣₂
      ∙ cong₂ H._·_ null null ∙ H.·IdR _)

  member : T.∥ Σ[ x ∈ fst X ] InBracket x ∥₁
  member = T.map2 (λ l r → J.L.value l r , T.∣ l , r , refl ∣₁) left-null right-null

module In {G : Group₀} (f : GroupHom X G)
  (kill : (x : fst Y) → isInKer f (Op.twice X (fst post x))) where
  private
    module U = GroupStr (snd G)
    h = compGroupHom post f
    abstract
      twice-zero : (x : fst Y) → isInKer h (Op.twice Y x)
      twice-zero x = cong (fst f) (pres· (snd post) x x) ∙ kill x

      before : (x : fst R.L) → isInKer h (fst R.pre x)
      before x = cong (fst h) (degree-action x) ∙ homPresℤ· h x (pos 24)
        ∙ multiply G (fst h x) 12 2 ∙ cong (pos 12 ℤ[ G ]·_)
          (cong (fst h x U.·_) (U.·IdR (fst h x)) ∙ sym (pres· (snd h) x x) ∙ twice-zero x)
        ∙ rUnitℤ· G (pos 12)

      after : J.L.Left → (x : fst R.R) → isInKer h (fst R.post x)
      after p = ST.elim (λ _ → isProp→isSet (U.is-set _ _)) λ u → cong (fst f)
        (cong ∣_∣₂ (sym (∘∙-assoc σ₁₆ a u) ∙ cong (_∘∙ u) p ∙ ΣPathP (refl , sym (rUnit refl))))
        ∙ pres1 (snd f)

    module On (p : J.L.Left) where
      module Q = R.Read h before (after p) using (independent)
      read : (x : fst R.G) → J.R.InBracket x → R.B.K.Candidate
      read x m = x , subst (λ u → u) (R.B.agree x) m
      abstract
        vanishes : (q : J.R.Left) (r : J.R.Right) → isInKer h (J.R.value q r)
        vanishes q r = T.rec (U.is-set _ _) (λ { (v , m) →
          Q.independent (read _ T.∣ q , r , refl ∣₁) (read _ m) ∙ twice-zero v }) (even r)

  abstract
    period : (x : fst X) → InBracket x → pos 24 ℤ[ G ]· fst f x ≡ U.1g
    period x m = sym (homPresℤ· f x (pos 24)) ∙ cong (fst f) (sym (degree-action x))
      ∙ T.rec2 (U.is-set _ _) (λ { (p , q , v) r → cong (fst f)
        (cong (ST.map (_∘∙ suspMap 32 d)) (sym v)
          ∙ J.With.shuffle p q r (isConnectedSubtr 3 14 (sphereConnected 16)))
        ∙ presinv (snd f) (fst post (J.R.value q r)) ∙ cong U.inv (On.vanishes p q r)
        ∙ GroupTheory.inv1g G }) m right
