{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HigherStems.CompanionMoore where

-- A canonical nonzero order-two class in the actual degree-sixteen
-- Moore cofiber. Every fourfold eleventh Toda class is its image under
-- an extension of the specified sigma_2 map. Nonvanishing of that image
-- is a further geometric obligation, not a consequence of this source class.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (ΣPathP)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (suspFun∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Range using (module Stem)
open import HopfLiftDesuspension using (suspend-composite-at)
import StemSeven.EtaPre as Pre
import HigherStems.EtaCube as Cube
import HigherStems.Eleventh as Eleven
import HigherStems.EleventhEtaFactor as Factor
import HigherStems.FourthVanishing as Fourth
import HigherStems.NullhomotopyUniqueness as Nulls
import HigherStems.TodaCofiber as Cofiber

module Companion = Factor.Companion
module C = Cofiber.For Eleven.left Eleven.middle Factor.eta-right

Moore : Pointed₀
Moore = C.Middle.Cofiber

G : Group₀
G = π'Gr 23 Moore

representative : Companion.RightNull → S₊∙ 24 →∙ Moore
representative q = C.coextension q ∘∙ Factor.eta-square

private
  module N = Cofiber.Pre Eleven.left Eleven.middle Factor.eta-right Factor.eta-tail
  module V = Nulls.FromVanishing (S₊∙ 23) (S₊∙ 20) Fourth.class-zero

  coextension-class : N.Target.Bracket.RightNull → fst G
  coextension-class q = ST.∣ N.Target.coextension q ∣₂

  abstract
    suspended-tail : suspFun∙ (fst Factor.eta-tail) ≡ Factor.eta-square
    suspended-tail = Pre.With.to-normal Factor.eta-tail
      ∙ suspend-composite-at 21 22 (Cube.eta 16) (Cube.eta 17)

    normalized : (q : Companion.RightNull) →
      representative q ≡ N.Target.coextension (N.N.right-null q)
    normalized q = cong (C.coextension q ∘∙_) (sym suspended-tail)
      ∙ N.coextension-natural q

    twice-tail : pos 2 ℤ[ π'Gr 23 (S₊∙ 22) ]· ST.∣ Factor.eta-square ∣₂
      ≡ GroupStr.1g (snd (π'Gr 23 (S₊∙ 22)))
    twice-tail = sym (homPresℤ· H ST.∣ Cube.eta 18 ∣₂ (pos 2))
      ∙ cong (fst H) (Cube.two-eta 18) ∙ IsGroupHom.pres1 (snd H)
      where
      H : GroupHom (π'Gr 23 (S₊∙ 23)) (π'Gr 23 (S₊∙ 22))
      H = π'∘∙Hom 23 (Cube.eta 17)

abstract
  collapse-representative : (q : Companion.RightNull) →
    C.collapse ∘∙ representative q ≡ Cube.cube 16
  collapse-representative q = sym (∘∙-assoc C.collapse (C.coextension q) Factor.eta-square)
    ∙ cong (_∘∙ Factor.eta-square)
      (C.coextension-collapse q ∙ Pre.With.to-normal Factor.eta-right)

  twice-representative : (q : Companion.RightNull) →
    pos 2 ℤ[ G ]· ST.∣ representative q ∣₂ ≡ GroupStr.1g (snd G)
  twice-representative q = sym (homPresℤ· H ST.∣ Factor.eta-square ∣₂ (pos 2))
    ∙ cong (fst H) twice-tail ∙ IsGroupHom.pres1 (snd H)
    where
    H : GroupHom (π'Gr 23 (S₊∙ 22)) G
    H = π'∘∙Hom 23 (C.coextension q)

  nonzero-representative : (q : Companion.RightNull) →
    ST.∣ representative q ∣₂ ≡ GroupStr.1g (snd G) → Empty.⊥
  nonzero-representative q null = Cube.nonzero-at-sixteen
    (sym (cong ST.∣_∣₂ (collapse-representative q))
      ∙ cong (fst H) null ∙ IsGroupHom.pres1 (snd H))
    where
    H : GroupHom G (π'Gr 23 (S₊∙ 21))
    H = π'∘∙Hom 23 C.collapse

  -- The right-null choice disappears after the two eta factors:
  -- the remaining nullhomotopies lie at S^23 -> S^20, with pi_4=0.
  independent : (q r : Companion.RightNull) →
    ST.∣ representative q ∣₂ ≡ ST.∣ representative r ∣₂
  independent q r = cong ST.∣_∣₂ (normalized q)
    ∙ PT.rec (ST.squash₂ _ _)
      (cong coextension-class)
      (V.equal {f = Eleven.middle ∘∙ (Factor.eta-right ∘∙ Factor.eta-tail)}
        (N.N.right-null q) (N.N.right-null r))
    ∙ cong ST.∣_∣₂ (sym (normalized r))

private
  Member : fst G → Type₀
  Member x = PT.∥ Σ[ q ∈ Companion.RightNull ] ST.∣ representative q ∣₂ ≡ x ∥₁

  Marked : Type₀
  Marked = Σ[ x ∈ fst G ] Member x

  marked-is-prop : isProp Marked
  marked-is-prop (x , px) (y , py) = ΣPathP
    (PT.rec2 (ST.squash₂ x y)
      (λ { (q , p) (r , e) → sym p ∙ independent q r ∙ e }) px py ,
      isProp→PathP (λ _ → PT.squash₁) _ _)

  null-exists : PT.∥ Companion.RightNull ∥₁
  null-exists = Iso.fun ST.PathIdTrunc₀Iso Factor.companion-right-zero

  marked : Marked
  marked = PT.rec marked-is-prop
    (λ q → ST.∣ representative q ∣₂ , PT.∣ q , refl ∣₁) null-exists

value : fst G
value = fst marked

abstract
  value-representative : (q : Companion.RightNull) → value ≡ ST.∣ representative q ∣₂
  value-representative q = PT.rec (ST.squash₂ _ _)
    (λ { (r , path) → sym path ∙ independent r q }) (snd marked)

  twice : pos 2 ℤ[ G ]· value ≡ GroupStr.1g (snd G)
  twice = PT.rec (ST.squash₂ _ _)
    (λ q → cong (pos 2 ℤ[ G ]·_) (value-representative q) ∙ twice-representative q) null-exists

  nonzero : value ≡ GroupStr.1g (snd G) → Empty.⊥
  nonzero null = PT.rec Empty.isProp⊥
    (λ q → nonzero-representative q (sym (value-representative q) ∙ null)) null-exists

  collapse-value : fst (π'∘∙Hom 23 C.collapse) value ≡ ST.∣ Cube.cube 16 ∣₂
  collapse-value = PT.rec (ST.squash₂ _ _)
    (λ q → cong (fst (π'∘∙Hom 23 C.collapse)) (value-representative q)
      ∙ cong ST.∣_∣₂ (collapse-representative q)) null-exists

-- Only the extension across the Moore cofiber still depends on the left
-- Toda nullhomotopy. The source class value is now fixed canonically.
image : Companion.LeftNull → fst (Stem.G 11 0)
image p = fst (π'∘∙Hom 23 (C.extension p)) value

abstract
  image-representative : (p : Companion.LeftNull) (q : Companion.RightNull) →
    image p ≡ Factor.product (Companion.from-choices (p , q))
  image-representative p q =
    cong (fst (π'∘∙Hom 23 (C.extension p))) (value-representative q)
    ∙ cong ST.∣_∣₂
      (sym (∘∙-assoc (C.extension p) (C.coextension q) Factor.eta-square)
        ∙ cong (_∘∙ Factor.eta-square) (C.factorization p q))

  four-through-marked : (c : Eleven.Candidate) →
    PT.∥ Σ[ p ∈ Companion.LeftNull ] pos 4 ℤ[ Stem.G 11 0 ]· fst c ≡ image p ∥₁
  four-through-marked c = PT.rec PT.squash₁
    (λ { (d , path) → PT.map
      (λ { ((p , q) , e) → p , path
        ∙ cong (ST.map Factor.product-representative) (sym e)
        ∙ sym (image-representative p q) }) (snd d) })
    (Factor.four-factors c)
