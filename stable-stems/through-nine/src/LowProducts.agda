{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LowProducts where

-- Products of the marked classes through total degree seven. In a product
-- f g the right factor g is applied first. Each calculation starts on the
-- first stable sphere of the product and suspends the two maps together.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.HLevels using (isProp→isOfHLevelSuc)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _∸_; +∸; snotz)
open import Cubical.Tactics.NatSolver using (solveℕ!)
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected using (isConnectedFun)
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.Data.Fin.Base using (toℕ-injective)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Sum.Base as Sum
open import Cubical.Data.Sigma using (ΣPathP)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ≅ℤ; πₙ'Sⁿ≅ℤ-idfun∙)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; isConnectedSuspMap)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; GroupIso→GroupEquiv; isPropIsGroupHom)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·ℤ)
open import StableStems.Range using (module Stem)
open import StableStems.ClassicalLow using (first; first-at-one)
open import StableStems.Third using (third-stem; third-stem-at-one)
open import StableStems.Third public using () renaming (generator to ν)
open import StableStems.Vanishing using (fourth-stem; fifth-stem)
open import StableSecond public using () renaming (eta-square-map to η²)
open import SuspendedEtaChain using (η₃)
open import HopfLiftDesuspension using (suspend-composite-at)
open import StemSeven.TwoRims using (eta-cube)
open import StemSeven.Residues using (reduce)
open import UnstableInvolution using (unique)
open import CayleyDicksonNuSquare public using (ν²)
import StableStems.SixthProducts as Sixth
import StemSeven.EtaPre as Pre

η : (k : ℕ) → Stem.Representative 1 k
η = Stem.suspend 1 η₃

-- The unit is the marked identity of degree one.
abstract
  unit-left : {A B : Pointed₀} (f : A →∙ B) → ∣ idfun∙ B ∘∙ f ∣₂ ≡ ∣ f ∣₂
  unit-left f = cong ∣_∣₂ (∘∙-idʳ f)

  unit-right : {A B : Pointed₀} (f : A →∙ B) → ∣ f ∘∙ idfun∙ A ∣₂ ≡ ∣ f ∣₂
  unit-right f = cong ∣_∣₂ (∘∙-idˡ f)

-- Degree zero of the graded ring. Use the same signed degree as in
-- StableStems.ClassicalLow, with n indexing the sphere S^(n+1).
module Degree (n : ℕ) where
  private
    S = S₊∙ (suc n)
    G = π'Gr n S
    e : GroupEquiv G ℤGroup
    e = GroupIso→GroupEquiv (πₙ'Sⁿ≅ℤ n)

  degree : (S →∙ S) → ℤ
  degree f = fst (fst e) ∣ f ∣₂

  abstract
    expand : (f : S →∙ S) → ∣ f ∣₂ ≡ degree f ℤ[ G ]· ∣ idfun∙ S ∣₂
    expand f = sym (retEq (fst e) ∣ f ∣₂)
      ∙ cong (invEq (fst e)) (sym (rUnitℤ·ℤ (degree f))
        ∙ cong (degree f ℤ[ ℤGroup ]·_) (sym (πₙ'Sⁿ≅ℤ-idfun∙ n))
        ∙ sym (homPresℤ· (GroupEquiv→GroupHom e) ∣ idfun∙ S ∣₂ (degree f)))
      ∙ retEq (fst e) _

    on-right : {A : Pointed₀} (f : S →∙ A) (d : S →∙ S) →
      ∣ f ∘∙ d ∣₂ ≡ degree d ℤ[ π'Gr n A ]· ∣ f ∣₂
    on-right {A} f d = cong (fst post) (expand d)
      ∙ homPresℤ· post ∣ idfun∙ S ∣₂ (degree d)
      ∙ cong (degree d ℤ[ π'Gr n A ]·_) (unit-right f)
      where
      post : GroupHom G (π'Gr n A)
      post = π'∘∙Hom n f

-- Every stable right factor desuspends merely, by Freudenthal. Since
-- additivity is a proposition, no choice of desuspension is needed.
module StableRight (s k : ℕ) where
  private
    module R = Stem s
    n = k + s
    m = k + (s + s)
    S = S₊∙ (R.dimension k)
    E = suspMap {A = S₊∙ (suc n)} m

    abstract
      connected : isConnectedFun (suc k) E
      connected = subst (λ i → isConnectedFun i E)
        (cong (_∸ m) expanded ∙ +∸ (suc k) m) (isConnectedSuspMap m n)
        where
        expanded : n + suc n ≡ suc k + m
        expanded = solveℕ!

  precompose : (g : R.Representative k) (A : Pointed₀) →
    GroupHom (π'Gr (suc n) A) (π'Gr (suc m) A)
  fst (precompose g A) = ST.map (_∘∙ g)
  snd (precompose g A) = Tr.rec
    (isProp→isOfHLevelSuc k (isPropIsGroupHom F H {f = ST.map (_∘∙ g)}))
    (λ { (v , p) → subst additive p (snd (Pre.With.At.by v A)) })
    (fst (connected g))
    where
    F = π'Gr (suc n) A
    H = π'Gr (suc m) A
    additive : R.Representative k → Type₀
    additive w = IsGroupHom (snd F) (ST.map (_∘∙ w)) (snd H)

  abstract
    degree-on-left : (d : S →∙ S) (g : R.Representative k) →
      ∣ d ∘∙ g ∣₂ ≡ Degree.degree (suc n) d ℤ[ R.G k ]· ∣ g ∣₂
    degree-on-left d g = cong (fst pre) (Degree.expand (suc n) d)
      ∙ homPresℤ· pre ∣ idfun∙ S ∣₂ a
      ∙ cong (a ℤ[ R.G k ]·_) (unit-left g)
      where
      pre : GroupHom (π'Gr (suc n) S) (R.G k)
      pre = precompose g S
      a : ℤ
      a = Degree.degree (suc n) d

    scale-product : {A : Pointed₀} (f : S →∙ A) (g : R.Representative k)
      (u : S →∙ A) (v : R.Representative k) (a b : ℤ)
      → ∣ u ∣₂ ≡ a ℤ[ π'Gr (suc n) A ]· ∣ f ∣₂
      → ∣ v ∣₂ ≡ b ℤ[ R.G k ]· ∣ g ∣₂
      → ∣ u ∘∙ v ∣₂ ≡ b ℤ[ π'Gr (suc m) A ]·
        (a ℤ[ π'Gr (suc m) A ]· ∣ f ∘∙ g ∣₂)
    scale-product {A} f g u v a b p q =
        cong (fst post) q ∙ homPresℤ· post ∣ g ∣₂ b
      ∙ cong (b ℤ[ π'Gr (suc m) A ]·_) (cong (fst pre) p ∙ homPresℤ· pre ∣ f ∣₂ a)
      where
      post : GroupHom (R.G k) (π'Gr (suc m) A)
      post = π'∘∙Hom (suc m) u
      pre : GroupHom (π'Gr (suc n) A) (π'Gr (suc m) A)
      pre = precompose g A

-- The cube is killed by 2 because its last factor is. The independent
-- nonvanishing test in TwoRims then singles out 12 in ℤ/24.
private
  open IsGroupHom
  module OrderTwo {G : Group₀} (e : GroupEquiv (ℤGroup/ 24) G) where
    open GroupStr (snd G)
    h = fst (fst e) (12 , tt)
    abstract
      nonzero : h ≡ 1g → Empty.⊥
      nonzero p = snotz (cong fst (sym (retEq (fst e) (12 , tt))
        ∙ cong (invEq (fst e)) (p ∙ sym (pres1 (snd e)))
        ∙ retEq (fst e) (0 , tt)))

      twice : pos 2 ℤ[ G ]· h ≡ 1g
      twice = sym (homPresℤ· (GroupEquiv→GroupHom e) (12 , tt) (pos 2))
        ∙ cong (fst (fst e)) (toℕ-injective {k = 24} (reduce 23 (12 , tt) 2))
        ∙ pres1 (snd e)

      identify : (x : fst G) → (x ≡ 1g → Empty.⊥) → pos 2 ℤ[ G ]· x ≡ 1g → x ≡ h
      identify x nz two = Sum.rec (λ z → Empty.rec (nz z)) (λ p → p)
        (unique e h x nonzero twice two)

  send : {G H : Group₀} (f : GroupHom G H) (x : fst G) →
    pos 2 ℤ[ G ]· x ≡ GroupStr.1g (snd G) →
    pos 2 ℤ[ H ]· fst f x ≡ GroupStr.1g (snd H)
  send f x p = sym (homPresℤ· f x (pos 2)) ∙ cong (fst f) p ∙ pres1 (snd f)

η³ = η 2 ∘∙ (η 3 ∘∙ η 4)

abstract
  cube-coordinate : ∣ η³ ∣₂ ≡ fst (fst (third-stem 0)) (12 , tt)
  cube-coordinate = OrderTwo.identify (third-stem 0) ∣ η³ ∣₂ eta-cube
    (send (π'∘∙Hom 7 (η 2)) ∣ η 3 ∘∙ η 4 ∣₂
      (send (π'∘∙Hom 7 (η 3)) ∣ η 4 ∣₂
        (cong (pos 2 ℤ[ Stem.G 1 4 ]·_) (sym (first-at-one 4))
          ∙ send (GroupEquiv→GroupHom (first 4)) (1 , tt) refl)))

  twelve : (k : ℕ) → fst (fst (third-stem k)) (12 , tt)
    ≡ pos 12 ℤ[ Stem.G 3 k ]· ∣ ν k ∣₂
  twelve k = cong (fst (fst (third-stem k)))
      (sym (toℕ-injective {k = 24} (reduce 23 (1 , tt) 12)))
    ∙ homPresℤ· (GroupEquiv→GroupHom (third-stem k)) (1 , tt) (pos 12)
    ∙ cong (pos 12 ℤ[ Stem.G 3 k ]·_) (third-stem-at-one k)

  η³≡12ν : ∣ η³ ∣₂ ≡ pos 12 ℤ[ Stem.G 3 0 ]· ∣ ν 0 ∣₂
  η³≡12ν = cube-coordinate ∙ twelve 0

-- In stem s, factor through S^(m+1) at the bottom of the stable range.
-- Suspending each arrow gives the same class as suspending the composite.
module Product (s m : ℕ) (f : S₊∙ (suc m) →∙ S₊∙ (Stem.dimension s 0))
  (g : S₊∙ (suc (Stem.index s 0)) →∙ S₊∙ (suc m)) where
  private module R = Stem s
  left : (k : ℕ) → S₊∙ (suc (k + m)) →∙ S₊∙ (R.dimension k)
  left zero = f
  left (suc k) = suspMap (k + m) (left k)

  right : (k : ℕ) → S₊∙ (suc (R.index k)) →∙ S₊∙ (suc (k + m))
  right zero = g
  right (suc k) = suspMap (R.index k) (right k)

  at : (k : ℕ) → fst (R.G k)
  at k = ∣ left k ∘∙ right k ∣₂

  abstract
    stabilize : (k : ℕ) → at k ≡ fst (fst (R.stabilize k)) ∣ f ∘∙ g ∣₂
    stabilize zero = refl
    stabilize (suc k) =
        cong ∣_∣₂ (sym (suspend-composite-at (k + m) (R.index k) (left k) (right k)))
      ∙ cong (fst (fst (R.step k))) (stabilize k)

    image : {x : fst (R.G 0)} → at 0 ≡ x →
      (k : ℕ) → at k ≡ fst (fst (R.stabilize k)) x
    image p k = stabilize k ∙ cong (fst (fst (R.stabilize k))) p

    vanishes : at 0 ≡ 1π' _ → (k : ℕ) → at k ≡ 1π' _
    vanishes p k = image p k ∙ pres1 (snd (R.stabilize k))

module ηη   = Product 2 4 (η 1) (η 2)
module ηη²  = Product 3 5 (η 2) (η² 2)
module η²η  = Product 3 6 (η² 1) (η 4)
module ην   = Product 4 6 (η 3) (ν 2)
module νη   = Product 4 8 (ν 1) (η 6)
module η²η² = Product 4 7 (η² 2) (η² 4)
module η²ν  = Product 5 8 (η² 3) (ν 4)
module νη²  = Product 5 9 (ν 2) (η² 6)
module νν   = Product 6 10 (ν 3) (ν 6)
module ην²  = Product 7 9 (η 6) (Stem.suspend 6 ν² 2)
module ν²η  = Product 7 14 (Stem.suspend 6 ν² 1) (η 12)

-- Compare the two associations with the same marked representative.
private
  abstract
    square-one : η² 1 ≡ η 2 ∘∙ η 3
    square-one = suspend-composite-at 4 5 (η 1) (η 2)

    square-two : η² 2 ≡ η 3 ∘∙ η 4
    square-two = cong (suspMap 6) square-one ∙ suspend-composite-at 5 6 (η 2) (η 3)

abstract
  η·η : (k : ℕ) → ηη.at k ≡ ∣ Stem.suspend 2 (η² 0) k ∣₂
  η·η k = ηη.stabilize k ∙ Stem.on-representative 2 (η² 0) k

  η·η² : (k : ℕ) → ηη².at k ≡ pos 12 ℤ[ Stem.G 3 k ]· ∣ ν k ∣₂
  η·η² k = ηη².image (cong ∣_∣₂ (cong (η 2 ∘∙_) square-two) ∙ cube-coordinate) k
    ∙ twelve k

  η²·η : (k : ℕ) → η²η.at k ≡ pos 12 ℤ[ Stem.G 3 k ]· ∣ ν k ∣₂
  η²·η k = η²η.image (cong ∣_∣₂ (cong (_∘∙ η 4) square-one
    ∙ ∘∙-assoc (η 2) (η 3) (η 4)) ∙ cube-coordinate) k ∙ twelve k

  η·ν : (k : ℕ) → ην.at k ≡ 1π' _
  η·ν k = isContr→isProp (fourth-stem k) _ _

  ν·η : (k : ℕ) → νη.at k ≡ 1π' _
  ν·η k = isContr→isProp (fourth-stem k) _ _

  η²·η² : (k : ℕ) → η²η².at k ≡ 1π' _
  η²·η² k = isContr→isProp (fourth-stem k) _ _

  η²·ν : (k : ℕ) → η²ν.at k ≡ 1π' _
  η²·ν k = isContr→isProp (fifth-stem k) _ _

  ν·η² : (k : ℕ) → νη².at k ≡ 1π' _
  ν·η² k = isContr→isProp (fifth-stem k) _ _

  ν·ν : (k : ℕ) → νν.at k ≡ ∣ Stem.suspend 6 ν² k ∣₂
  ν·ν k = νν.image Sixth.marked-product k ∙ Stem.on-representative 6 ν² k

-- In degree seven the target is no longer trivial. Reassociate the
-- actual suspended ν² to expose a factor in the zero fourth stem.
private
  zero-left : {A B C : Pointed₀} (f : B →∙ C) (g : A →∙ B) →
    ∣ f ∣₂ ≡ ∣ const∙ B C ∣₂ → ∣ f ∘∙ g ∣₂ ≡ ∣ const∙ A C ∣₂
  zero-left f g p = cong (ST.map (_∘∙ g)) p
    ∙ cong ∣_∣₂ (ΣPathP (refl , sym (rUnit refl)))

  zero-right : {A B : Pointed₀} {m : ℕ} (f : A →∙ B) (g : S₊∙ (suc m) →∙ A) →
    ∣ g ∣₂ ≡ 1π' _ → ∣ f ∘∙ g ∣₂ ≡ 1π' _
  zero-right {m = m} f g p =
    cong (fst (π'∘∙Hom m f)) p ∙ pres1 (snd (π'∘∙Hom m f))

abstract
  η·ν² : (k : ℕ) → ην².at k ≡ 1π' _
  η·ν² = ην².vanishes
    (cong (ST.map (η 6 ∘∙_)) (sym (ν·ν 2))
      ∙ cong ∣_∣₂ (sym (∘∙-assoc (η 6) (ν 5) (ν 8)))
      ∙ zero-left (η 6 ∘∙ ν 5) (ν 8) (η·ν 3))

  ν²·η : (k : ℕ) → ν²η.at k ≡ 1π' _
  ν²·η = ν²η.vanishes
    (cong (ST.map (_∘∙ η 12)) (sym (ν·ν 1))
      ∙ cong ∣_∣₂ (∘∙-assoc (ν 4) (ν 7) (η 12))
      ∙ zero-right (ν 4) (ν 7 ∘∙ η 12) (ν·η 6))
