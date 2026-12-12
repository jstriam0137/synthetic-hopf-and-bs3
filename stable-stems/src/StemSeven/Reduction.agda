{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.Reduction where

open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Data.Int using (ℤ; pos; -_; abs)
open import Cubical.Data.Nat.Base using (ℕ; _·_)
open import Cubical.Data.Nat.Properties using (snotz)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Relation.Nullary.Base using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Homotopy.HopfInvariant.Homomorphism using (GroupHom-HopfInvariant-π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Exact using (im∈ker)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.FiniteFamilyBound using (Bound; ImageBound)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.Projection hiding (module On)
import StemSeven.Projection as P
import HopfKernel.WhiteheadSquare as Squares
open Squares.Eight using (whitehead-invariant-signed; whitehead-invariant)
open import StemSeven.HopfUnit using (invariant-signed)
import StemSeven.Signs as Signed
import StemThree.StableFiniteBound as Finite
import StemSeven.JamesDescent as James
import HopfInvariantSection as Section

module AA = GroupStr (snd A)
module GG = GroupStr (snd G)
module ZZ = GroupStr (snd ℤGroup)
module SA = Signed.At A
module AB = SA.Abelian (π'-comm 13)
module SZ = Signed.At ℤGroup

H : GroupHom A ℤGroup
H = GroupHom-HopfInvariant-π' 6

abstract
  H-square : SZ.Signed (fst H W.square) (pos 2)
  H-square = whitehead-invariant-signed

  H-square-nonzero : ¬ fst H W.square ≡ pos 0
  H-square-nonzero p = snotz (sym whitehead-invariant ∙ cong abs p)

module Detect = Section.Detect H W.E W.square H-square-nonzero W.kernel→multiple

-- All multiples of every Hopf-invariant-zero class survive the quotient.
abstract
  survives : (a : fst A) → fst H a ≡ pos 0 → (n : ℤ)
    → isInKer W.E (n ℤ[ A ]· a) → n ℤ[ A ]· a ≡ AA.1g
  survives a ha n p = Detect.distinguishes (n ℤ[ A ]· a) AA.1g
    (homPresℤ· H a n ∙ cong (n ℤ[ ℤGroup ]·_) ha ∙ rUnitℤ· ℤGroup n)
    (IsGroupHom.pres1 (snd H)) (p ∙ sym (IsGroupHom.pres1 (snd W.E)))

  -- Orient the square, leaving the supplied projection unchanged.
  orient : (a : fst A) → SZ.Signed (fst H a) (pos 1)
    → Σ[ v ∈ fst A ] (SA.Signed v W.square × (fst H (pos 2 ℤ[ A ]· a) ≡ fst H v))
  orient a s = pick s H-square
    where
    pick : SZ.Signed (fst H a) (pos 1) → SZ.Signed (fst H W.square) (pos 2)
      → Σ[ v ∈ fst A ] (SA.Signed v W.square × (fst H (pos 2 ℤ[ A ]· a) ≡ fst H v))
    pick (inl p) (inl q) = W.square , inl refl , homPresℤ· H a (pos 2)
      ∙ cong (pos 2 ℤ[ ℤGroup ]·_) p ∙ sym q
    pick (inr p) (inr q) = W.square , inl refl , homPresℤ· H a (pos 2)
      ∙ cong (pos 2 ℤ[ ℤGroup ]·_) p ∙ sym q
    pick (inl p) (inr q) = AA.inv W.square , inr refl , homPresℤ· H a (pos 2)
      ∙ cong (pos 2 ℤ[ ℤGroup ]·_) p ∙ sym (IsGroupHom.presinv (snd H) W.square ∙ cong -_ q)
    pick (inr p) (inl q) = AA.inv W.square , inr refl , homPresℤ· H a (pos 2)
      ∙ cong (pos 2 ℤ[ ℤGroup ]·_) p ∙ sym (IsGroupHom.presinv (snd H) W.square ∙ cong -_ q)

NoHalf : Type₀
NoHalf = ¬ SA.Half W.square

module On (f : Projection) (sphere : SphereFibre f) where
  open P.On f public
  module DD = GroupStr (snd D)
  module SD = Signed.At D
  module DB = SD.Abelian (π'-comm 12)

  abstract
    unit : SZ.Signed (fst H h) (pos 1)
    unit = invariant-signed f sphere

  module S = Section.Split col ∂ H exact onto
    (subst (λ a → SZ.Signed (fst H a) (pos 1)) (sym at-one) unit)
  lift : GroupHom D G
  lift = compGroupHom S.section W.E

  abstract
    lift-injective : isInjective lift
    lift-injective d p = sym (S.section-boundary d)
      ∙ cong (fst ∂) (Detect.distinguishes (fst S.section d) AA.1g
        (S.section-invariant d) (IsGroupHom.pres1 (snd H)) (p ∙ sym (IsGroupHom.pres1 (snd W.E))))
      ∙ IsGroupHom.pres1 (snd ∂)

    lift-reflects : (k : ℤ) (d : fst D)
      → k ℤ[ G ]· fst lift d ≡ GG.1g → k ℤ[ D ]· d ≡ DD.1g
    lift-reflects k d p = lift-injective _ (homPresℤ· lift d k ∙ p)

    lift-preserves : (k : ℤ) (d : fst D)
      → k ℤ[ D ]· d ≡ DD.1g → k ℤ[ G ]· fst lift d ≡ GG.1g
    lift-preserves k d p = sym (homPresℤ· lift d k) ∙ cong (fst lift) p ∙ IsGroupHom.pres1 (snd lift)

    bound-from-fibre : {m : ℕ} → Bound m (fst D) → Bound (2 · m) (fst G)
    bound-from-fibre = Finite.bound-target {A = A} {D = D} {P = G} W.E H lift
      (λ a p → T.∣ fst ∂ a , cong (fst W.E) (S.section-unique a p) ∣₁)
      W.square H-square W.square-suspends-to-zero W.suspension-onto

    bound : {m : ℕ} → Bound m (fst D₇) → Bound (2 · m) (fst G)
    bound bd = bound-from-fibre (fibre-bound sphere bd)

    bound-from-five : ImageBound 30 (fst James.double) → Bound 240 (fst G)
    bound-from-five bd = bound {120} (James.bound bd)

  oriented = orient h unit
  v = fst oriented
  sign = fst (snd oriented)
  c : fst A
  c = (pos 2 ℤ[ A ]· h) AA.· AA.inv v

  abstract
    normalized : fst H c ≡ pos 0
    normalized = IsGroupHom.pres· (snd H) _ _
      ∙ cong₂ ZZ._·_ (snd (snd oriented)) (IsGroupHom.presinv (snd H) v)
      ∙ ZZ.·InvR (fst H v)

    correction-survives : (k : ℤ) → isInKer W.E (k ℤ[ A ]· c) → k ℤ[ A ]· c ≡ AA.1g
    correction-survives = survives c normalized

    suspended : fst W.E c ≡ pos 2 ℤ[ G ]· x
    suspended = IsGroupHom.pres· (snd W.E) _ _
      ∙ cong₂ GG._·_ (homPresℤ· W.E h (pos 2)) (IsGroupHom.presinv (snd W.E) v
        ∙ cong GG.inv (Signed.At.zero G (Signed.At.map G W.E sign) W.square-suspends-to-zero)
        ∙ GroupTheory.inv1g G)
      ∙ GG.·IdR _

    boundary : SD.Signed (fst ∂ c) b
    boundary = subst (λ d → SD.Signed d b) (sym read) (SD.opposite (SD.map ∂ sign))
      where
      kill : fst ∂ h ≡ DD.1g
      kill = im∈ker (exact h) T.∣ pos 1 , at-one ∣₁
      read : fst ∂ c ≡ DD.inv (fst ∂ v)
      read = IsGroupHom.pres· (snd ∂) _ _
        ∙ cong₂ DD._·_ (homPresℤ· ∂ h (pos 2) ∙ cong (pos 2 ℤ[ D ]·_) kill
          ∙ rUnitℤ· D (pos 2)) (IsGroupHom.presinv (snd ∂) v) ∙ DD.·IdL _

    lift-boundary : fst lift (fst ∂ c) ≡ pos 2 ℤ[ G ]· x
    lift-boundary = cong (fst W.E) (S.section-unique c normalized) ∙ suspended

    stable→boundary : (n : ℕ) → pos (n · 2) ℤ[ G ]· x ≡ GG.1g
      → pos n ℤ[ D ]· b ≡ DD.1g
    stable→boundary n p = SD.zero (SD.reverse (DB.scale (pos n) boundary))
      (lift-reflects (pos n) (fst ∂ c) (cong (pos n ℤ[ G ]·_) lift-boundary
        ∙ sym (multiply G x n 2) ∙ p))

    boundary→stable : (n : ℕ) → pos n ℤ[ D ]· b ≡ DD.1g
      → pos (n · 2) ℤ[ G ]· x ≡ GG.1g
    boundary→stable n p = multiply G x n 2
      ∙ cong (pos n ℤ[ G ]·_) (sym lift-boundary)
      ∙ lift-preserves (pos n) (fst ∂ c) (SD.zero (DB.scale (pos n) boundary) p)

    -- Divisibility of ∂w by two is equivalent to divisibility of w by two.
    half-up : SD.Half b → SA.Half W.square
    half-up db = SA.Abelian.half (π'-comm 13) (SA.reverse sign)
      (AB.half-difference h v (fst S.section (fst dc))
        (sym (S.section-unique c normalized) ∙ cong (fst S.section) (sym (snd dc))
          ∙ homPresℤ· S.section (fst dc) (pos 2)))
      where
      dc : SD.Half (fst ∂ c)
      dc = DB.half {x = fst ∂ c} {y = b} boundary db

    half-down : SA.Half W.square → SD.Half b
    half-down (z , p) = fst ∂ z , sym (homPresℤ· ∂ z (pos 2)) ∙ cong (fst ∂) p
