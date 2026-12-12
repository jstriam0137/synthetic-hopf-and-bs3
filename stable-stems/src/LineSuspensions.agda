{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=120 #-}
module LineSuspensions where

-- Naturality at the Thom sphere of the marked projective line.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (_≃_; isEquiv; invEq; invEquiv; retEq; equivToIso)
open import Cubical.Foundations.Isomorphism using (Iso; invIso; isoToEquiv)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Int using (ℤ; pos; _·_)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Sn.Degree using (degree)
open import Cubical.HITs.Susp using (Susp; Susp∙; suspFun; congSuspEquiv; merid; north; south; ΩSuspAdjointIso; toSusp)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_)
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv; idGroupEquiv)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import CrossPower using (power)
open import LineAdjunction using (Q; pack; module On)
open import LineRead using (norm; module Read)
open import DiagonalTorus using (Line; o)
open import StemSeven.ProjectiveExtension using (circle)
open import JoinSlots using (Q')

iterate : (n : ℕ) {X Y : Type₀} → X ≃ Y → Q' n X ≃ Q' n Y
iterate zero e = e
iterate (suc n) e = iterate n (congSuspEquiv e)

through : (n : ℕ) {X Y : Type₀} → (X → Y) → Q' n X → Q' n Y
through zero i = i
through (suc n) i = through n (suspFun i)

abstract
  through-equiv : (n : ℕ) {X Y : Type₀} (i : X ≃ Y) → isEquiv (through n (fst i))
  through-equiv zero i = snd i
  through-equiv (suc n) i = through-equiv n (congSuspEquiv i)

circle-chart : Q' 14 (Line o) ≃ S₊ 15
circle-chart = isoToEquiv (invIso (equivToIso (through 14 (invEq circle) , through-equiv 14 (invEquiv circle))))

opaque
  seal : (n : ℕ) {A B : Pointed₀} → (Q n A →∙ B) → A →∙ (Ω^ n) B
  seal n {A} {B} = pack n {A} {B}

private
  pre : {X Y : Type₀} {B : Pointed₀} (i : X → Y) →
    (Susp∙ Y →∙ B) → (Susp∙ X →∙ B)
  pre i f = (fst f ∘ suspFun i) , snd f


  abstract
    lower-pre : {X Y : Type₀} (B : Pointed₀) (i : X → Y) (f : Susp∙ (Susp Y) →∙ B) →
      pre i (Iso.inv (ΩSuspAdjointIso {A = Susp∙ Y} {B = B}) f) ≡
      Iso.inv (ΩSuspAdjointIso {A = Susp∙ X} {B = B}) (pre (suspFun i) f)
    lower-pre {X} {Y} B i f = sym (Iso.ret a (pre i h))
      ∙ cong (Iso.inv a) (nat h ∙ cong (pre (suspFun i)) (Iso.sec b f))
      where
      a : Iso (Susp∙ X →∙ Ω B) (Susp∙ (Susp X) →∙ B)
      a = ΩSuspAdjointIso {A = Susp∙ X} {B = B}
      b : Iso (Susp∙ Y →∙ Ω B) (Susp∙ (Susp Y) →∙ B)
      b = ΩSuspAdjointIso {A = Susp∙ Y} {B = B}
      h : Susp∙ Y →∙ Ω B
      h = Iso.inv b f
      nat : (g : Susp∙ Y →∙ Ω B) → Iso.fun a (pre i g) ≡ pre (suspFun i) (Iso.fun b g)
      nat g j = funExt
        {f = fst (Iso.fun a (pre i g))} {g = fst (pre (suspFun i) (Iso.fun b g))}
        (λ { north → refl ; south → refl ; (merid x k) → refl }) j , refl

  index : ℕ → ℕ → ℕ
  index zero k = k
  index (suc n) k = index n (suc k)

  abstract
    down : (n k : ℕ) (B : Pointed₀) → GroupEquiv (π'Gr (index n k) B) (π'Gr k ((Ω^ n) B))
    down zero k B = idGroupEquiv
    down (suc n) k B = compGroupEquiv (down n (suc k) B) (On.down ((Ω^ n) B) k)

  top : (n k : ℕ) {X : Type₀} (B : Pointed₀) (i : S₊ (suc k) → X) →
    (Q n (Susp∙ X) →∙ B) → S₊∙ (suc (index n (suc k))) →∙ B
  top zero k B i f = pre i f
  top (suc n) k B i f = top n (suc k) B (suspFun i) f

  abstract
    combine : (n k : ℕ) {X : Type₀} (B : Pointed₀) (i : S₊ (suc k) → X)
      (f : Q n (Susp∙ X) →∙ B) →
      ST.∣ pre i (pack n {Susp∙ X} {B} f) ∣₂ ≡
      fst (fst (down n (suc k) B)) ST.∣ top n k B i f ∣₂
    combine zero k B i f = refl
    combine (suc n) k {X} B i f = cong ST.∣_∣₂
      (lower-pre ((Ω^ n) B) i (pack n {Susp∙ (Susp X)} {B} f))
      ∙ cong (fst (fst (On.down ((Ω^ n) B) (suc k)))) (combine n (suc k) B (suspFun i) f)


  opaque
    unfolding seal
    read-top : (n k : ℕ) {X : Type₀} (B : Pointed₀) (i : S₊ (suc k) → X)
      (f : Q n (Susp∙ X) →∙ B)
      (d : GroupEquiv (π'Gr (index n (suc k)) B) ℤGroup) →
      fst (fst (compGroupEquiv (invGroupEquiv (down n (suc k) B)) d))
        ST.∣ pre i (seal n {Susp∙ X} {B} f) ∣₂ ≡
      fst (fst d) ST.∣ top n k B i f ∣₂
    read-top n k B i f d = cong (fst (fst (compGroupEquiv (invGroupEquiv (down n (suc k) B)) d)))
      (combine n k B i f) ∙ cong (fst (fst d)) (retEq (fst (down n (suc k) B)) ST.∣ top n k B i f ∣₂)

S = S₊∙ 15
B = S₊∙ 16
Y = (Ω^ 14) B
V = Q 13 (Susp∙ (Line o))
D = down 13 1 (Ω B)

coord : GroupEquiv (π'Gr 1 Y) ℤGroup
coord = compGroupEquiv (invGroupEquiv D) (Read.c 14)

project : (V →∙ Ω B) → S₊∙ 2 →∙ Y
project f = pre (invEq circle) (seal 13 {Susp∙ (Line o)} {Ω B} f)

val : (S₊∙ 2 →∙ Y) → ℤ
val f = fst (fst coord) ST.∣ f ∣₂

abstract
  pack-coord : (f : typ V → typ (Ω B)) →
    val (project (norm V B f)) ≡ Read.val 14 (norm S B (f ∘ invEq circle-chart))
  pack-coord f = read-top 13 0 (Ω B) (invEq circle) (norm V B f) (Read.c 14)

  result : (f : typ V → typ (Ω B)) (n : ℕ) (g : typ S → typ S) →
    ((x : typ S) → f (invEq circle-chart x) ≡ power n (toSusp S (g x))) →
    val (project (norm V B f)) ≡ pos n · degree 15 g
  result f n g h = pack-coord f
    ∙ cong (Read.val 14 ∘ norm S B) (funExt h)
    ∙ Read.read 14 n g
