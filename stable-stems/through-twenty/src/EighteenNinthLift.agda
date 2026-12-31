{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenNinthLift where

-- All correction classes lift through the connecting map. One lift
-- of the third-stem generator is enough in addition to suspensions.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)

private module CyclicLiftDivision where
  -- For a short exact sequence with cyclic quotient one lift of a
  -- generator tests divisibility, once the kernel has been treated.
  open import Cubical.Data.Nat.Base using (ℕ)
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
  open import StemSeven.TorsionTransfer using (Comm)
  import ScalarDivision
  open IsGroupHom

  module At {B C U : Group₀} (d : GroupHom B C) (c : Comm U)
    (p : ℕ) (f : GroupHom B U) where
    module D = ScalarDivision.At U c p
    module Y = GroupStr (snd B)
    private
      module A = GroupStr (snd C)

      abstract
        combine : (x y : fst B) → fst d x ≡ fst d y → D.Has (fst f x) →
          ((v : fst B) → isInKer d v → D.Has (fst f v)) → D.Has (fst f y)
        combine x y t h k = subst D.Has
          (sym (pres· (snd f) x z) ∙ cong (fst f) (Y.·Assoc x (Y.inv x) y
            ∙ cong (Y._· y) (Y.·InvR x) ∙ Y.·IdL _))
          (D.combine _ _ h (k z (pres· (snd d) (Y.inv x) y
            ∙ cong₂ A._·_ (presinv (snd d) x) (sym t) ∙ A.·InvL _)))
          where
          z : fst B
          z = Y.inv x Y.· y

    Spans : fst C → Type₀
    Spans w = (y : fst C) → T.∥ Σ[ n ∈ ℕ ] pos n ℤ[ C ]· w ≡ y ∥₁

    abstract
      divide : (x : fst B) → Spans (fst d x) → D.Has (fst f x) →
        ((v : fst B) → isInKer d v → D.Has (fst f v)) → (y : fst B) → D.Has (fst f y)
      divide x spans h k y = T.rec T.squash₁ (λ { (n , t) → combine _ y
        (homPresℤ· d x (pos n) ∙ t) (T.map (λ { (z , m) → pos n ℤ[ U ]· z ,
          homPresℤ· D.P z (pos n) ∙ cong (pos n ℤ[ U ]·_) m ∙ sym (homPresℤ· f x (pos n)) }) h) k })
        (spans (fst d y))

private module MooreThirdLine where
  -- A cyclic Moore comparison in degree 22 bounds the entire third
  -- stem above it by a single composite of order dividing three.
  open import Cubical.Foundations.Equiv using (invEq)
  open import Cubical.Data.Nat.Base using (ℕ)
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
  open import RelativeMultiple using (Killed)
  open import ThreeByThree using (Period; send)
  open import StemSeven.Cyclic120 using (module Chart)
  open import CyclicMooreTop using (Covers)
  import StemSeven.EtaPre as Pre

  K = π'Gr 24 (S₊∙ 22)
  rise = suspMapπ'Hom {A = S₊∙ 21} 23

  module At (e : GroupEquiv (ℤGroup/ 24) K) (onto : isSurjective rise)
    (G : Pointed₀) (chart : T.∥ GroupEquiv (ℤGroup/ 3) (π'Gr 21 G) ∥₁)
    (cov : Covers G) where
    B = π'Gr 24 G
    Axis = S₊∙ 22 →∙ G
    module A = Chart 23 K e
    value : Axis → fst B
    value v = fst (π'∘∙Hom 24 v) A.generator

    private
      abstract
        ternary : (v : Axis) (y : fst K) → Period 3 B (fst (π'∘∙Hom 24 v) y)
        ternary v y = T.rec (S.squash₂ _ _) (λ { (z , p) → subst (Period 3 B)
          (cong (fst (π'∘∙Hom 24 v)) p) (below z) }) (onto y)
          where
          below : (z : π' 24 (S₊∙ 21)) → Period 3 B (fst (π'∘∙Hom 24 v) (fst rise z))
          below = S.elim (λ _ → S.isSetPathImplicit) λ g →
            send {n = 3} (Pre.With.At.by g G) S.∣ v ∣₂
              (T.rec (S.squash₂ _ _) (λ c → Chart.period 2 _ c S.∣ v ∣₂) chart)

    abstract
      period : Killed 3 B
      period z = T.rec (S.squash₂ _ _) (λ { (v , all) → T.rec (S.squash₂ _ _)
        (λ { (y , p) → subst (Period 3 B) p (ternary v y) }) (all z) }) cov

      spans : (v : Axis) → isSurjective (π'∘∙Hom 24 v) →
        (z : fst B) → T.∥ Σ[ n ∈ ℕ ] pos n ℤ[ B ]· value v ≡ z ∥₁
      spans v all z = T.map (λ { (y , t) → fst (invEq (fst e) y) ,
        sym (homPresℤ· (π'∘∙Hom 24 v) A.generator (pos (fst (invEq (fst e) y))))
          ∙ cong (fst (π'∘∙Hom 24 v)) (A.generates y) ∙ t }) (all z)

open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.Group.Base using (Group₀)
open import StemSeven.TorsionTransfer using (Comm)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import RelativeMultiple using (Killed)
open import ThreeByThree using (Period; send)
open import EightLetterComparison using (James; Agreement)
open import EightLetterFibre using (X)
import EightLetterFibre
import EightLetterTop
import CyclicColumnKernel
import LoopHopf
open IsGroupHom

open import StemThree.TwoPrimaryReadout using (multiply)
open import EighteenNinthEntrance using (Y; E₇; E; module L)
open import CyclicMooreTop using (Covers)
open import PrimaryVanishing using (Free)
module Line = MooreThirdLine

import ScalarDivision
import TernaryRelativeSpan
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Algebra.Group.Base using (GroupStr)

D₇ = π'Gr 23 (S₊∙ 7)
D₈ = π'Gr 25 (S₊∙ 8)

module At (h : James) (a : Agreement h) where
  open EightLetterFibre.On h a using (module F; module G; j)
  private module Next = L.With h j (λ _ → refl) 25
  module Source = L.Source 25
  D = π'Gr 25 F.fib
  B = π'Gr 24 G.fib
  project = compGroupHom Next.project Source.up
  j₈ = G.A→B 25
  boundary = G.B→fib 24
  inject = G.fib→A 24
  Test = T.∥ GroupEquiv (ℤGroup/ 3) (π'Gr 21 G.fib) ∥₁
  Doubles = (y : fst Y) → isInIm project (pos 2 ℤ[ Y ]· y)
  Bottom = (z : fst B) → isInIm E₇ (fst inject z)

  module Given (e : GroupEquiv (ℤGroup/ 24) Line.K) (onto : isSurjective Line.rise)
    (free : Free 3 D₇) (mono : isInjective E₇)
    (t : Test) (cov : Covers G.fib) (dbl : Doubles) (bottom : Bottom) where
    module A = Line.At e onto G.fib t cov
    Mark : fst D → Type₀
    Mark x = Σ[ v ∈ A.Axis ] isSurjective (π'∘∙Hom 24 v) × (fst boundary x ≡ A.value v)

    abstract
      zero : (z : fst B) → isInKer inject z
      zero z = T.rec (S.squash₂ _ _) (λ { (v , q) → sym q
        ∙ cong (fst E₇) (free v (mono _ (homPresℤ· E₇ v (pos 3)
          ∙ cong (pos 3 ℤ[ π'Gr 24 X ]·_) q ∙ send {n = 3} inject z (A.period z))))
        ∙ pres1 (snd E₇) }) (bottom z)

      lifts : isSurjective boundary
      lifts z = G.Ker-fib→A⊂Im-B→fib 24 z (zero z)

      marked : T.∥ Σ[ x ∈ fst D ] Mark x ∥₁
      marked = T.rec T.squash₁ (λ { (v , all) → T.map
        (λ { (x , q) → x , v , all , q }) (lifts (A.value v)) }) cov

      triples : (y : fst Y) → isInIm E (pos 6 ℤ[ Y ]· y)
      triples y = T.rec T.squash₁ (λ { (x , p) → T.map (λ { (v , q) →
        v , Next.square v ∙ cong (fst project) q ∙ homPresℤ· project x (pos 3)
          ∙ cong (pos 3 ℤ[ Y ]·_) p ∙ sym (multiply Y y 3 2) })
        (G.Ker-B→fib⊂Im-A→B 24 _ (homPresℤ· boundary x (pos 3) ∙ A.period _)) }) (dbl y)

    module To {U : Group₀} (c : Comm U) (r : GroupHom Y U) where
      f = compGroupHom project r
      module K = CyclicLiftDivision.At boundary c 3 f
      module P = K.D
      First = (v : fst D₈) → P.Has (fst r (fst E v))
      All = (y : fst Y) → P.Has (fst r y)

      abstract
        detect : First → (x : fst D) → Mark x → P.Has (fst f x) → All
        detect first x (v , all , q) m y = P.drop 2 2 1 refl _ (T.rec T.squash₁
          (λ { (z , p) → subst P.Has (cong (fst r) p ∙ homPresℤ· r y (pos 2))
            (K.divide x (subst K.Spans (sym q) (A.spans v all)) m kernel z) }) (dbl y))
          where
          kernel : (z : fst D) → isInKer boundary z → P.Has (fst f z)
          kernel z k = T.rec T.squash₁ (λ { (w , t) → subst P.Has
            (cong (fst r) (Next.square w) ∙ cong (fst f) t) (first w) })
            (G.Ker-B→fib⊂Im-A→B 24 z k)

    -- The kernel on S⁹ of the obstruction modulo 3 consists
    -- of triples once the incoming suspension image does.
    module Quotient (first : (x : fst D₈) → ScalarDivision.At.Has Y (π'-comm 25 {A = S₊∙ 9}) 3 (fst E x)) where
      private
        c = π'-comm 25 {A = S₊∙ 9}
        module R = ScalarDivision.At Y c 3
        module K = TernaryRelativeSpan.Cyclic B
        module U = GroupStr (snd Y)
        abstract
          kernel : (z : fst D) → isInKer boundary z → R.Has (fst project z)
          kernel z k = T.rec T.squash₁ (λ { (w , t) → subst R.Has
            (Next.square w ∙ cong (fst project) t) (first w) })
            (G.Ker-B→fib⊂Im-A→B 24 z k)

          cyclic : T.∥ Σ[ v ∈ fst B ] K.Spans v ∥₁
          cyclic = T.map (λ { (_ , v , all , _) → A.value v , A.spans v all }) marked

        module Q = TernaryRelativeSpan.At {Y} {D} {B} c project boundary dbl kernel A.period cyclic

      abstract
        span : (u : fst Y) → ¬ R.Has u → (x : fst Y) →
          T.∥ Σ[ n ∈ ℕ ] R.Has (x U.· U.inv (pos n ℤ[ Y ]· u)) ∥₁
        span = Q.span
