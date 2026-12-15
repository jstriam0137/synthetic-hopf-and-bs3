{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module Epsilon where

-- Stabilize the generator of π₁₁(S³). A lift of degree two on
-- Cη₄ computes its image in Cη₁₀ and distinguishes it from ση.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid; Susp∙; suspFun∙)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting∙)
open import SuspendedClasses using (up∙; module Right; normalize; compose; pointed)
open import SuspendedEtaChain using (η₄)
open import StableStems.ClassicalLow using (first)
open import UnstableClient using (eleven-five)
open import CayleyDicksonPointedProjection using (projection-pointed)
open import HopfProducts using (module Suspensions)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.CellCollapse using (collapse)
import StemSeven.EtaPre as Pre
import Toda
import ConeTestEta as Test
open import SuspensionComposition using (iterate)
import SuspensionComposition as Iter
import LowClassification as Low
import ConeMarked as M
import ConeSuspension
import EighthStem as Eight
import EtaSigma

-- For a Toda triple (f,g,h), let v be the coextension of g in Cf.
-- The other nullhomotopy exhibits v ∘ Σh as a map on the bottom
-- cell. We keep the homotopy before truncation to suspend it later.
module CofiberFactorization {m n : ℕ} {A D : Pointed₀} (f : S₊∙ (suc n) →∙ D)
  (g : S₊∙ (suc m) →∙ S₊∙ (suc n)) (h : A →∙ S₊∙ (suc m))
  (p : f ∘∙ g ≡ const∙ _ _) (q : g ∘∙ h ≡ const∙ _ _) where
  private
    module Bracket = Toda.Triple (idfun∙ D) f g
    module B = PointedArrow f
    a = pt (S₊∙ (suc n))
    i = B.quotient
    post : (x : typ A) → fst f (fst g (fst h x)) ≡ pt D
    post x = cong (λ u → fst u (fst h x)) p
    pre : (x : typ A) → fst g (fst h x) ≡ a
    pre x = cong (λ u → fst u x) q
    loop : (x : typ A) → fst f a ≡ pt D
    loop x = sym (cong (fst f) (pre x)) ∙ post x

  v : S₊∙ (suc (suc m)) →∙ B.Cofiber
  v = Bracket.coextension p

  bottom : Susp∙ (typ A) →∙ D
  fst bottom north = fst f a
  fst bottom south = pt D
  fst bottom (merid x j) = loop x j
  snd bottom = snd f

  private
    agree : (x : typ B.Cofiber) → fst (connecting∙ (fst f)) x ≡ collapse x
    agree (inl tt) = refl
    agree (inr _) = refl
    agree (push _ t) = refl

    slide : {y : S₊ (suc n)} (r : y ≡ a) (s : fst f y ≡ pt D) →
      push y ∙ cong (fst i) s ≡ push a ∙ cong (fst i) (sym (cong (fst f) r) ∙ s)
    slide {y} r s = cong (λ t → push y ∙ cong (fst i) t) (lUnit s)
      ∙ (λ j → push (r j) ∙ cong (fst i) ((λ k → fst f (r (j ∧ ~ k))) ∙ s))

    compare : (x : typ (Susp∙ (typ A))) → fst (v ∘∙ suspFun∙ (fst h)) x ≡ fst (i ∘∙ bottom) x
    compare north = push a
    compare south = refl
    compare (merid x j) k = square k j
      where
      u = cong (fst i) (loop x)
      square : PathP (λ t → push a t ≡ fst i (pt D))
        (push (fst g (fst h x)) ∙ cong (fst i) (post x)) u
      square = subst (λ w → PathP (λ t → push a t ≡ fst i (pt D)) w u)
        (sym (slide (pre x) (post x))) (symP (compPath-filler' (push a) u))

  abstract
    lift : connecting∙ (fst f) ∘∙ v ≡ suspMap m g
    lift = cong (_∘∙ v) (ΣPathP (funExt agree , refl)) ∙ Bracket.lift p

    factor : fst (i ∘∙ bottom) ≡ fst (v ∘∙ suspFun∙ (fst h))
    factor = sym (funExt compare)

-- The two nullhomotopies of the triple (η₄, 2, ν₅²) already exist
-- on S⁴. Use a literal suspension for the final factor, to retain
-- additivity below the stable range.
private module LowTriple where
  module Two = Iter.Degree 4
  private
    module N = Suspensions 3 projection-pointed
    square : S₊∙ 10 →∙ S₊∙ 4
    square = projection-pointed ∘∙ N.marked 2

  ν² : S₊∙ 11 →∙ S₊∙ 5
  ν² = up∙ 1 square

  Left = η₄ ∘∙ Two.d ≡ const∙ _ _
  RightNull = Two.d ∘∙ ν² ≡ const∙ _ _

  private
    P = π'∘∙Hom 4 η₄
    Q = Right.pre square (S₊∙ 5)

    abstract
      first-zero : ∣ η₄ ∘∙ Two.d ∣₂ ≡ 1π' 5
      first-zero = cong (fst P) Two.double ∙ homPresℤ· P ∣ Two.id ∣₂ (pos 2)
        ∙ Chart.period 1 (π'Gr 4 (S₊∙ 4)) (first 1) ∣ η₄ ∘∙ Two.id ∣₂

      second-zero : ∣ Two.d ∘∙ ν² ∣₂ ≡ 1π' 11
      second-zero = cong (fst Q) Two.double ∙ homPresℤ· Q ∣ Two.id ∣₂ (pos 2)
        ∙ Chart.period 1 (π'Gr 10 (S₊∙ 5)) eleven-five ∣ Two.id ∘∙ ν² ∣₂

  abstract
    left : T.∥ Left ∥₁
    left = Iso.fun ST.PathIdTrunc₀Iso first-zero

    right : T.∥ RightNull ∥₁
    right = Iso.fun ST.PathIdTrunc₀Iso second-zero

    marked : up∙ 7 ν² ≡ M.ν₁₂ ∘∙ M.ν₁₅
    marked = compose 8 projection-pointed (N.marked 2)
      ∙ cong₂ _∘∙_ (N.agrees 7) (cong (up∙ 8) (sym (N.agrees 2)) ∙ N.agrees 10)

-- A lift of the degree-two map in Cη₁₀ sends ν₁₂² to 2Vν.
-- Excision kills the possible discrepancy on the first factor ν₁₂
-- because the fifth stem vanishes.
private module Cone where
  private
    module N = Suspensions 3 projection-pointed
    module D = Eight.Cone
    S = S₊∙ 12
    C = M.Cη₁₀
    P = π'∘∙Hom 14 M.q
    by-first = Pre.With.At.by (N.marked 6) S
    by-last = Pre.With.At.by (N.marked 9) C

    abstract
      reads : fst P D.V ≡ ∣ M.ν₁₂ ∣₂
      reads = T.rec (ST.squash₂ _ _) (λ { (v , p) →
        cong (fst P) (D.computes v p) ∙ cong ∣_∣₂ p }) M.lifts

  module On (v : S →∙ C) (degree : ∣ M.q ∘∙ v ∣₂ ≡ pos 2 ℤ[ π'Gr 11 S ]· ∣ idfun∙ S ∣₂) where
    abstract
      lift-ν : ∣ v ∘∙ M.ν₁₂ ∣₂ ≡ pos 2 ℤ[ π'Gr 14 C ]· D.V
      lift-ν = Test.Covariant.On.mono M.η₁₀
        {∣ v ∘∙ M.ν₁₂ ∣₂} {pos 2 ℤ[ π'Gr 14 C ]· D.V}
        (cong ∣_∣₂ (sym (∘∙-assoc M.q v M.ν₁₂))
          ∙ cong (fst by-first) degree ∙ homPresℤ· by-first ∣ idfun∙ S ∣₂ (pos 2)
          ∙ cong (pos 2 ℤ[ π'Gr 14 S ]·_) (cong ∣_∣₂ (∘∙-idʳ M.ν₁₂) ∙ sym reads)
          ∙ sym (homPresℤ· P D.V (pos 2)))

      detects : ∣ v ∘∙ (M.ν₁₂ ∘∙ M.ν₁₅) ∣₂ ≡ D.double
      detects = cong ∣_∣₂ (sym (∘∙-assoc v M.ν₁₂ M.ν₁₅))
        ∙ cong (fst by-last) lift-ν ∙ homPresℤ· by-last D.V (pos 2)

-- Six suspensions carry the factorization to Cη₁₀. Its nonzero image
-- singles out the generator in π₁₂(S⁴), which is the suspension from S³.
open LowTriple using (ν²; Left; RightNull; left; right; marked; module Two)

private
  module Raise = Iter.Along 11 3
  E = Raise.E 6
  module C = ConeSuspension.At η₄
  e : C.source 6 →∙ M.Cη₁₀
  e = ≃∙map (C.equiv 6)
  i = PointedArrow.quotient η₄
  j = PointedArrow.quotient M.η₁₀
  q = connecting∙ (fst η₄)
  read : π' 12 (S₊∙ 4) → π' 18 M.Cη₁₀
  read x = fst Eight.i₊ (fst E x)
  open IsGroupHom
  chart = fst Low.twelve-four

ε : π' 18 (S₊∙ 10)
ε = fst (iterate 10 2 7) Low.generator

module With (p : Left) (r : RightNull) where
  module L = CofiberFactorization η₄ Two.d ν² p r
  private
    u : S₊∙ 12 →∙ M.Cη₁₀
    u = e ∘∙ up∙ 6 L.v

    abstract
      degree : ∣ M.q ∘∙ u ∣₂ ≡ pos 2 ℤ[ π'Gr 11 (S₊∙ 12) ]· ∣ idfun∙ (S₊∙ 12) ∣₂
      degree = pointed (isConnectedSubtr 3 10 (sphereConnected 12)) (M.q ∘∙ u) (up∙ 7 Two.d)
        (funExt (λ x → C.top 6 (fst (up∙ 6 L.v) x)) ∙ cong fst
          (sym (compose 6 q L.v) ∙ cong (up∙ 6) (L.lift ∙ sym (normalize 4 Two.d))))
        ∙ Two.raised 7

      factor : e ∘∙ up∙ 6 (i ∘∙ L.bottom) ≡ u ∘∙ (M.ν₁₂ ∘∙ M.ν₁₅)
      factor = cong (e ∘∙_) (cong (λ h → up∙ 5 (suspFun∙ h)) L.factor
          ∙ compose 6 L.v (up∙ 1 ν²) ∙ cong (up∙ 6 L.v ∘∙_) marked)
        ∙ sym (∘∙-assoc e (up∙ 6 L.v) (M.ν₁₂ ∘∙ M.ν₁₅))

      con : isConnected 11 (typ M.Cη₁₀)
      con = isConnectedCofib 9 (isConnectedFunCancel' (fst M.η₁₀) (λ _ → tt) 10
        (isConnected→isConnectedFun 11 (sphereConnected 10))
        (isConnected→isConnectedFun 10 (isConnectedSubtr 10 2 (sphereConnected 11))))

      identify : read ∣ L.bottom ∣₂ ≡ Eight.Cone.double
      identify = cong (fst Eight.i₊) (Raise.computes 6 L.bottom)
        ∙ pointed (isConnectedSubtr 3 8 con) (j ∘∙ up∙ 6 L.bottom) (e ∘∙ up∙ 6 (i ∘∙ L.bottom))
          (funExt λ x → sym (C.bottom 6 (fst (up∙ 6 L.bottom) x))
            ∙ cong (λ z → fst e (fst z x)) (sym (compose 6 i L.bottom)))
        ∙ cong ∣_∣₂ factor ∙ Cone.On.detects u degree

  abstract
    generator : ∣ L.bottom ∣₂ ≡ fst Low.E₃ Low.generator
    generator = sym (secEq chart ∣ L.bottom ∣₂)
      ∙ ℤ/2-elim {A = λ b → read (fst chart b) ≡ Eight.Cone.double → fst chart b ≡ fst Low.E₃ Low.generator}
        (λ h → Empty.rec (Eight.Cone.double-nonzero (sym h ∙ cong read (pres1 (snd Low.twelve-four))
          ∙ cong (fst Eight.i₊) (pres1 (snd E)) ∙ pres1 (snd Eight.i₊))))
        (λ _ → sym Low.suspend-three) (invEq chart ∣ L.bottom ∣₂)
        (cong read (secEq chart ∣ L.bottom ∣₂) ∙ identify)

    detects : fst Eight.i₊ ε ≡ Eight.Cone.double
    detects = cong read (sym generator) ∙ identify

abstract
  detect : fst Eight.i₊ ε ≡ Eight.Cone.double
  detect = T.rec2 (ST.squash₂ _ _) With.detects left right

  nonzero : ε ≡ 1π' 18 → Empty.⊥
  nonzero p = Eight.Cone.double-nonzero (sym detect ∙ cong (fst Eight.i₊) p ∙ pres1 (snd Eight.i₊))

  distinct : ε ≡ Eight.ση → Empty.⊥
  distinct p = Eight.Cone.double-nonzero (sym detect ∙ cong (fst Eight.i₊) p ∙ EtaSigma.killed)
