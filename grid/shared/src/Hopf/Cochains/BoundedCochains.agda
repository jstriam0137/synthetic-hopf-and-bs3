{-# OPTIONS --safe --cubical #-}
module Hopf.Cochains.BoundedCochains where

-- Cells and incidence witnesses remain symbolic; only the rank is bounded.
-- Explicit interval bodies for constant paths avoid expensive inference of
-- the hidden endpoint of refl at the larger cochain types.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (Unit*; tt*)

module Construction {ℓ : Level}
  (Cell : Type ℓ) (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (rank : Cell → ℕ) where

  Region : Type (ℓ-suc ℓ)
  Region = Cell → Type ℓ

  Certificate : Region → Cell → Type ℓ
  Certificate U p = (q : Cell) → inclusive q p → U q

  Below : Cell → Region
  Below p q = proper q p

  includeFaces : {U : Region} {p : Cell} → Certificate U p →
    (q : Cell) → Below p q → U q
  includeFaces u q h = u q (weaken h)

  mapCertificate : {U V : Region} → ((q : Cell) → U q → V q) →
    {p : Cell} → Certificate U p → Certificate V p
  mapCertificate j u q h = j q (u q h)

  Cochain0 : Region → Type ℓ → Type ℓ
  Cochain0 U X = Unit*
  res0 : {U V : Region} → ((q : Cell) → U q → V q) →
    {X : Type ℓ} → Cochain0 V X → Cochain0 U X
  res0 j s = tt*
  const0 : (U : Region) {X : Type ℓ} → X → Cochain0 U X
  const0 U x = tt*
  record Cochain1 (U : Region) (X : Type ℓ) : Type ℓ where
    constructor cochain1
    field
      lower1 : Cochain0 U X
      layer1 : (p : Cell) → rank p ≡ 0 → (u : Certificate U p) →
        Σ X (λ x → res0 (includeFaces u) {X = X} lower1 ≡ const0 (Below p) x)
  open Cochain1 public
  res1 : {U V : Region} → ((q : Cell) → U q → V q) →
    {X : Type ℓ} → Cochain1 V X → Cochain1 U X
  res1 j {X = X} s = cochain1 (res0 j {X = X} (lower1 s)) λ p r u → layer1 s p r (mapCertificate j u)
  const1 : (U : Region) {X : Type ℓ} → X → Cochain1 U X
  const1 U x = cochain1 (const0 U x) λ p r u → x , λ _ → const0 (Below p) x
  res-id1 : {X : Type ℓ} (U : Region) (s : Cochain1 U X) → res1 (λ q u → u) s ≡ s
  res-id1 U s = refl
  res-compose1 : {X : Type ℓ} {U V W : Region}
    (f : (q : Cell) → U q → V q) (g : (q : Cell) → V q → W q) (s : Cochain1 W X) →
    res1 f (res1 g s) ≡ res1 (λ q u → g q (f q u)) s
  res-compose1 f g s = refl
  res-constant1 : {X : Type ℓ} {U V : Region} (j : (q : Cell) → U q → V q) (x : X) →
    res1 j (const1 V x) ≡ const1 U x
  res-constant1 {U = U} j x _ = const1 U x
  record Cochain2 (U : Region) (X : Type ℓ) : Type ℓ where
    constructor cochain2
    field
      lower2 : Cochain1 U X
      layer2 : (p : Cell) → rank p ≡ 1 → (u : Certificate U p) →
        Σ X (λ x → res1 (includeFaces u) {X = X} lower2 ≡ const1 (Below p) x)
  open Cochain2 public
  res2 : {U V : Region} → ((q : Cell) → U q → V q) →
    {X : Type ℓ} → Cochain2 V X → Cochain2 U X
  res2 j {X = X} s = cochain2 (res1 j {X = X} (lower2 s)) λ p r u → layer2 s p r (mapCertificate j u)
  const2 : (U : Region) {X : Type ℓ} → X → Cochain2 U X
  const2 U x = cochain2 (const1 U x) λ p r u → x , λ _ → const1 (Below p) x
  res-id2 : {X : Type ℓ} (U : Region) (s : Cochain2 U X) → res2 (λ q u → u) s ≡ s
  res-id2 U s = refl
  res-compose2 : {X : Type ℓ} {U V W : Region}
    (f : (q : Cell) → U q → V q) (g : (q : Cell) → V q → W q) (s : Cochain2 W X) →
    res2 f (res2 g s) ≡ res2 (λ q u → g q (f q u)) s
  res-compose2 f g s = refl
  res-constant2 : {X : Type ℓ} {U V : Region} (j : (q : Cell) → U q → V q) (x : X) →
    res2 j (const2 V x) ≡ const2 U x
  res-constant2 {U = U} j x _ = const2 U x
  record Cochain3 (U : Region) (X : Type ℓ) : Type ℓ where
    constructor cochain3
    field
      lower3 : Cochain2 U X
      layer3 : (p : Cell) → rank p ≡ 2 → (u : Certificate U p) →
        Σ X (λ x → res2 (includeFaces u) {X = X} lower3 ≡ const2 (Below p) x)
  open Cochain3 public
  res3 : {U V : Region} → ((q : Cell) → U q → V q) →
    {X : Type ℓ} → Cochain3 V X → Cochain3 U X
  res3 j {X = X} s = cochain3 (res2 j {X = X} (lower3 s)) λ p r u → layer3 s p r (mapCertificate j u)
  const3 : (U : Region) {X : Type ℓ} → X → Cochain3 U X
  const3 U x = cochain3 (const2 U x) λ p r u → x , λ _ → const2 (Below p) x
  res-id3 : {X : Type ℓ} (U : Region) (s : Cochain3 U X) → res3 (λ q u → u) s ≡ s
  res-id3 U s = refl
  res-compose3 : {X : Type ℓ} {U V W : Region}
    (f : (q : Cell) → U q → V q) (g : (q : Cell) → V q → W q) (s : Cochain3 W X) →
    res3 f (res3 g s) ≡ res3 (λ q u → g q (f q u)) s
  res-compose3 f g s = refl
  res-constant3 : {X : Type ℓ} {U V : Region} (j : (q : Cell) → U q → V q) (x : X) →
    res3 j (const3 V x) ≡ const3 U x
  res-constant3 {U = U} j x _ = const3 U x
  record Cochain4 (U : Region) (X : Type ℓ) : Type ℓ where
    constructor cochain4
    field
      lower4 : Cochain3 U X
      layer4 : (p : Cell) → rank p ≡ 3 → (u : Certificate U p) →
        Σ X (λ x → res3 (includeFaces u) {X = X} lower4 ≡ const3 (Below p) x)
  open Cochain4 public
  res4 : {U V : Region} → ((q : Cell) → U q → V q) →
    {X : Type ℓ} → Cochain4 V X → Cochain4 U X
  res4 j {X = X} s = cochain4 (res3 j {X = X} (lower4 s)) λ p r u → layer4 s p r (mapCertificate j u)
  const4 : (U : Region) {X : Type ℓ} → X → Cochain4 U X
  const4 U x = cochain4 (const3 U x) λ p r u → x , λ _ → const3 (Below p) x
  res-id4 : {X : Type ℓ} (U : Region) (s : Cochain4 U X) → res4 (λ q u → u) s ≡ s
  res-id4 U s = refl
  res-compose4 : {X : Type ℓ} {U V W : Region}
    (f : (q : Cell) → U q → V q) (g : (q : Cell) → V q → W q) (s : Cochain4 W X) →
    res4 f (res4 g s) ≡ res4 (λ q u → g q (f q u)) s
  res-compose4 f g s = refl
  res-constant4 : {X : Type ℓ} {U V : Region} (j : (q : Cell) → U q → V q) (x : X) →
    res4 j (const4 V x) ≡ const4 U x
  res-constant4 {U = U} j x _ = const4 U x
  record Cochain5 (U : Region) (X : Type ℓ) : Type ℓ where
    constructor cochain5
    field
      lower5 : Cochain4 U X
      layer5 : (p : Cell) → rank p ≡ 4 → (u : Certificate U p) →
        Σ X (λ x → res4 (includeFaces u) {X = X} lower5 ≡ const4 (Below p) x)
  open Cochain5 public
  res5 : {U V : Region} → ((q : Cell) → U q → V q) →
    {X : Type ℓ} → Cochain5 V X → Cochain5 U X
  res5 j {X = X} s = cochain5 (res4 j {X = X} (lower5 s)) λ p r u → layer5 s p r (mapCertificate j u)
  const5 : (U : Region) {X : Type ℓ} → X → Cochain5 U X
  const5 U x = cochain5 (const4 U x) λ p r u → x , λ _ → const4 (Below p) x
  res-id5 : {X : Type ℓ} (U : Region) (s : Cochain5 U X) → res5 (λ q u → u) s ≡ s
  res-id5 U s = refl
  res-compose5 : {X : Type ℓ} {U V W : Region}
    (f : (q : Cell) → U q → V q) (g : (q : Cell) → V q → W q) (s : Cochain5 W X) →
    res5 f (res5 g s) ≡ res5 (λ q u → g q (f q u)) s
  res-compose5 f g s = refl
  res-constant5 : {X : Type ℓ} {U V : Region} (j : (q : Cell) → U q → V q) (x : X) →
    res5 j (const5 V x) ≡ const5 U x
  res-constant5 {U = U} j x _ = const5 U x
  record Cochain6 (U : Region) (X : Type ℓ) : Type ℓ where
    constructor cochain6
    field
      lower6 : Cochain5 U X
      layer6 : (p : Cell) → rank p ≡ 5 → (u : Certificate U p) →
        Σ X (λ x → res5 (includeFaces u) {X = X} lower6 ≡ const5 (Below p) x)
  open Cochain6 public
  res6 : {U V : Region} → ((q : Cell) → U q → V q) →
    {X : Type ℓ} → Cochain6 V X → Cochain6 U X
  res6 j {X = X} s = cochain6 (res5 j {X = X} (lower6 s)) λ p r u → layer6 s p r (mapCertificate j u)
  const6 : (U : Region) {X : Type ℓ} → X → Cochain6 U X
  const6 U x = cochain6 (const5 U x) λ p r u → x , λ _ → const5 (Below p) x
  res-id6 : {X : Type ℓ} (U : Region) (s : Cochain6 U X) → res6 (λ q u → u) s ≡ s
  res-id6 U s = refl
  res-compose6 : {X : Type ℓ} {U V W : Region}
    (f : (q : Cell) → U q → V q) (g : (q : Cell) → V q → W q) (s : Cochain6 W X) →
    res6 f (res6 g s) ≡ res6 (λ q u → g q (f q u)) s
  res-compose6 f g s = refl
  res-constant6 : {X : Type ℓ} {U V : Region} (j : (q : Cell) → U q → V q) (x : X) →
    res6 j (const6 V x) ≡ const6 U x
  res-constant6 {U = U} j x _ = const6 U x
  record Cochain7 (U : Region) (X : Type ℓ) : Type ℓ where
    constructor cochain7
    field
      lower7 : Cochain6 U X
      layer7 : (p : Cell) → rank p ≡ 6 → (u : Certificate U p) →
        Σ X (λ x → res6 (includeFaces u) {X = X} lower7 ≡ const6 (Below p) x)
  open Cochain7 public
  res7 : {U V : Region} → ((q : Cell) → U q → V q) →
    {X : Type ℓ} → Cochain7 V X → Cochain7 U X
  res7 j {X = X} s = cochain7 (res6 j {X = X} (lower7 s)) λ p r u → layer7 s p r (mapCertificate j u)
  const7 : (U : Region) {X : Type ℓ} → X → Cochain7 U X
  const7 U x = cochain7 (const6 U x) λ p r u → x , λ _ → const6 (Below p) x
  res-id7 : {X : Type ℓ} (U : Region) (s : Cochain7 U X) → res7 (λ q u → u) s ≡ s
  res-id7 U s = refl
  res-compose7 : {X : Type ℓ} {U V W : Region}
    (f : (q : Cell) → U q → V q) (g : (q : Cell) → V q → W q) (s : Cochain7 W X) →
    res7 f (res7 g s) ≡ res7 (λ q u → g q (f q u)) s
  res-compose7 f g s = refl
  res-constant7 : {X : Type ℓ} {U V : Region} (j : (q : Cell) → U q → V q) (x : X) →
    res7 j (const7 V x) ≡ const7 U x
  res-constant7 {U = U} j x _ = const7 U x
  record Cochain8 (U : Region) (X : Type ℓ) : Type ℓ where
    constructor cochain8
    field
      lower8 : Cochain7 U X
      layer8 : (p : Cell) → rank p ≡ 7 → (u : Certificate U p) →
        Σ X (λ x → res7 (includeFaces u) {X = X} lower8 ≡ const7 (Below p) x)
  open Cochain8 public
  res8 : {U V : Region} → ((q : Cell) → U q → V q) →
    {X : Type ℓ} → Cochain8 V X → Cochain8 U X
  res8 j {X = X} s = cochain8 (res7 j {X = X} (lower8 s)) λ p r u → layer8 s p r (mapCertificate j u)
  const8 : (U : Region) {X : Type ℓ} → X → Cochain8 U X
  const8 U x = cochain8 (const7 U x) λ p r u → x , λ _ → const7 (Below p) x
  res-id8 : {X : Type ℓ} (U : Region) (s : Cochain8 U X) → res8 (λ q u → u) s ≡ s
  res-id8 U s = refl
  res-compose8 : {X : Type ℓ} {U V W : Region}
    (f : (q : Cell) → U q → V q) (g : (q : Cell) → V q → W q) (s : Cochain8 W X) →
    res8 f (res8 g s) ≡ res8 (λ q u → g q (f q u)) s
  res-compose8 f g s = refl
  res-constant8 : {X : Type ℓ} {U V : Region} (j : (q : Cell) → U q → V q) (x : X) →
    res8 j (const8 V x) ≡ const8 U x
  res-constant8 {U = U} j x _ = const8 U x
  record Cochain9 (U : Region) (X : Type ℓ) : Type ℓ where
    constructor cochain9
    field
      lower9 : Cochain8 U X
      layer9 : (p : Cell) → rank p ≡ 8 → (u : Certificate U p) →
        Σ X (λ x → res8 (includeFaces u) {X = X} lower9 ≡ const8 (Below p) x)
  open Cochain9 public
  res9 : {U V : Region} → ((q : Cell) → U q → V q) →
    {X : Type ℓ} → Cochain9 V X → Cochain9 U X
  res9 j {X = X} s = cochain9 (res8 j {X = X} (lower9 s)) λ p r u → layer9 s p r (mapCertificate j u)
  const9 : (U : Region) {X : Type ℓ} → X → Cochain9 U X
  const9 U x = cochain9 (const8 U x) λ p r u → x , λ _ → const8 (Below p) x
  res-id9 : {X : Type ℓ} (U : Region) (s : Cochain9 U X) → res9 (λ q u → u) s ≡ s
  res-id9 U s = refl
  res-compose9 : {X : Type ℓ} {U V W : Region}
    (f : (q : Cell) → U q → V q) (g : (q : Cell) → V q → W q) (s : Cochain9 W X) →
    res9 f (res9 g s) ≡ res9 (λ q u → g q (f q u)) s
  res-compose9 f g s = refl
  res-constant9 : {X : Type ℓ} {U V : Region} (j : (q : Cell) → U q → V q) (x : X) →
    res9 j (const9 V x) ≡ const9 U x
  res-constant9 {U = U} j x _ = const9 U x
  record Cochain10 (U : Region) (X : Type ℓ) : Type ℓ where
    constructor cochain10
    field
      lower10 : Cochain9 U X
      layer10 : (p : Cell) → rank p ≡ 9 → (u : Certificate U p) →
        Σ X (λ x → res9 (includeFaces u) {X = X} lower10 ≡ const9 (Below p) x)
  open Cochain10 public
  res10 : {U V : Region} → ((q : Cell) → U q → V q) →
    {X : Type ℓ} → Cochain10 V X → Cochain10 U X
  res10 j {X = X} s = cochain10 (res9 j {X = X} (lower10 s)) λ p r u → layer10 s p r (mapCertificate j u)
  const10 : (U : Region) {X : Type ℓ} → X → Cochain10 U X
  const10 U x = cochain10 (const9 U x) λ p r u → x , λ _ → const9 (Below p) x
  res-id10 : {X : Type ℓ} (U : Region) (s : Cochain10 U X) → res10 (λ q u → u) s ≡ s
  res-id10 U s = refl
  res-compose10 : {X : Type ℓ} {U V W : Region}
    (f : (q : Cell) → U q → V q) (g : (q : Cell) → V q → W q) (s : Cochain10 W X) →
    res10 f (res10 g s) ≡ res10 (λ q u → g q (f q u)) s
  res-compose10 f g s = refl
  res-constant10 : {X : Type ℓ} {U V : Region} (j : (q : Cell) → U q → V q) (x : X) →
    res10 j (const10 V x) ≡ const10 U x
  res-constant10 {U = U} j x _ = const10 U x
  record Cochain11 (U : Region) (X : Type ℓ) : Type ℓ where
    constructor cochain11
    field
      lower11 : Cochain10 U X
      layer11 : (p : Cell) → rank p ≡ 10 → (u : Certificate U p) →
        Σ X (λ x → res10 (includeFaces u) {X = X} lower11 ≡ const10 (Below p) x)
  open Cochain11 public
  res11 : {U V : Region} → ((q : Cell) → U q → V q) →
    {X : Type ℓ} → Cochain11 V X → Cochain11 U X
  res11 j {X = X} s = cochain11 (res10 j {X = X} (lower11 s)) λ p r u → layer11 s p r (mapCertificate j u)
  const11 : (U : Region) {X : Type ℓ} → X → Cochain11 U X
  const11 U x = cochain11 (const10 U x) λ p r u → x , λ _ → const10 (Below p) x
  res-id11 : {X : Type ℓ} (U : Region) (s : Cochain11 U X) → res11 (λ q u → u) s ≡ s
  res-id11 U s = refl
  res-compose11 : {X : Type ℓ} {U V W : Region}
    (f : (q : Cell) → U q → V q) (g : (q : Cell) → V q → W q) (s : Cochain11 W X) →
    res11 f (res11 g s) ≡ res11 (λ q u → g q (f q u)) s
  res-compose11 f g s = refl
  res-constant11 : {X : Type ℓ} {U V : Region} (j : (q : Cell) → U q → V q) (x : X) →
    res11 j (const11 V x) ≡ const11 U x
  res-constant11 {U = U} j x _ = const11 U x
  record Cochain12 (U : Region) (X : Type ℓ) : Type ℓ where
    constructor cochain12
    field
      lower12 : Cochain11 U X
      layer12 : (p : Cell) → rank p ≡ 11 → (u : Certificate U p) →
        Σ X (λ x → res11 (includeFaces u) {X = X} lower12 ≡ const11 (Below p) x)
  open Cochain12 public
  res12 : {U V : Region} → ((q : Cell) → U q → V q) →
    {X : Type ℓ} → Cochain12 V X → Cochain12 U X
  res12 j {X = X} s = cochain12 (res11 j {X = X} (lower12 s)) λ p r u → layer12 s p r (mapCertificate j u)
  const12 : (U : Region) {X : Type ℓ} → X → Cochain12 U X
  const12 U x = cochain12 (const11 U x) λ p r u → x , λ _ → const11 (Below p) x
  res-id12 : {X : Type ℓ} (U : Region) (s : Cochain12 U X) → res12 (λ q u → u) s ≡ s
  res-id12 U s = refl
  res-compose12 : {X : Type ℓ} {U V W : Region}
    (f : (q : Cell) → U q → V q) (g : (q : Cell) → V q → W q) (s : Cochain12 W X) →
    res12 f (res12 g s) ≡ res12 (λ q u → g q (f q u)) s
  res-compose12 f g s = refl
  res-constant12 : {X : Type ℓ} {U V : Region} (j : (q : Cell) → U q → V q) (x : X) →
    res12 j (const12 V x) ≡ const12 U x
  res-constant12 {U = U} j x _ = const12 U x
  record Cochain13 (U : Region) (X : Type ℓ) : Type ℓ where
    constructor cochain13
    field
      lower13 : Cochain12 U X
      layer13 : (p : Cell) → rank p ≡ 12 → (u : Certificate U p) →
        Σ X (λ x → res12 (includeFaces u) {X = X} lower13 ≡ const12 (Below p) x)
  open Cochain13 public
  res13 : {U V : Region} → ((q : Cell) → U q → V q) →
    {X : Type ℓ} → Cochain13 V X → Cochain13 U X
  res13 j {X = X} s = cochain13 (res12 j {X = X} (lower13 s)) λ p r u → layer13 s p r (mapCertificate j u)
  const13 : (U : Region) {X : Type ℓ} → X → Cochain13 U X
  const13 U x = cochain13 (const12 U x) λ p r u → x , λ _ → const12 (Below p) x
  res-id13 : {X : Type ℓ} (U : Region) (s : Cochain13 U X) → res13 (λ q u → u) s ≡ s
  res-id13 U s = refl
  res-compose13 : {X : Type ℓ} {U V W : Region}
    (f : (q : Cell) → U q → V q) (g : (q : Cell) → V q → W q) (s : Cochain13 W X) →
    res13 f (res13 g s) ≡ res13 (λ q u → g q (f q u)) s
  res-compose13 f g s = refl
  res-constant13 : {X : Type ℓ} {U V : Region} (j : (q : Cell) → U q → V q) (x : X) →
    res13 j (const13 V x) ≡ const13 U x
  res-constant13 {U = U} j x _ = const13 U x
  record Cochain14 (U : Region) (X : Type ℓ) : Type ℓ where
    constructor cochain14
    field
      lower14 : Cochain13 U X
      layer14 : (p : Cell) → rank p ≡ 13 → (u : Certificate U p) →
        Σ X (λ x → res13 (includeFaces u) {X = X} lower14 ≡ const13 (Below p) x)
  open Cochain14 public
  res14 : {U V : Region} → ((q : Cell) → U q → V q) →
    {X : Type ℓ} → Cochain14 V X → Cochain14 U X
  res14 j {X = X} s = cochain14 (res13 j {X = X} (lower14 s)) λ p r u → layer14 s p r (mapCertificate j u)
  const14 : (U : Region) {X : Type ℓ} → X → Cochain14 U X
  const14 U x = cochain14 (const13 U x) λ p r u → x , λ _ → const13 (Below p) x
  res-id14 : {X : Type ℓ} (U : Region) (s : Cochain14 U X) → res14 (λ q u → u) s ≡ s
  res-id14 U s = refl
  res-compose14 : {X : Type ℓ} {U V W : Region}
    (f : (q : Cell) → U q → V q) (g : (q : Cell) → V q → W q) (s : Cochain14 W X) →
    res14 f (res14 g s) ≡ res14 (λ q u → g q (f q u)) s
  res-compose14 f g s = refl
  res-constant14 : {X : Type ℓ} {U V : Region} (j : (q : Cell) → U q → V q) (x : X) →
    res14 j (const14 V x) ≡ const14 U x
  res-constant14 {U = U} j x _ = const14 U x
  record Cochain15 (U : Region) (X : Type ℓ) : Type ℓ where
    constructor cochain15
    field
      lower15 : Cochain14 U X
      layer15 : (p : Cell) → rank p ≡ 14 → (u : Certificate U p) →
        Σ X (λ x → res14 (includeFaces u) {X = X} lower15 ≡ const14 (Below p) x)
  open Cochain15 public
  res15 : {U V : Region} → ((q : Cell) → U q → V q) →
    {X : Type ℓ} → Cochain15 V X → Cochain15 U X
  res15 j {X = X} s = cochain15 (res14 j {X = X} (lower15 s)) λ p r u → layer15 s p r (mapCertificate j u)
  const15 : (U : Region) {X : Type ℓ} → X → Cochain15 U X
  const15 U x = cochain15 (const14 U x) λ p r u → x , λ _ → const14 (Below p) x
  res-id15 : {X : Type ℓ} (U : Region) (s : Cochain15 U X) → res15 (λ q u → u) s ≡ s
  res-id15 U s = refl
  res-compose15 : {X : Type ℓ} {U V W : Region}
    (f : (q : Cell) → U q → V q) (g : (q : Cell) → V q → W q) (s : Cochain15 W X) →
    res15 f (res15 g s) ≡ res15 (λ q u → g q (f q u)) s
  res-compose15 f g s = refl
  res-constant15 : {X : Type ℓ} {U V : Region} (j : (q : Cell) → U q → V q) (x : X) →
    res15 j (const15 V x) ≡ const15 U x
  res-constant15 {U = U} j x _ = const15 U x
  record Cochain16 (U : Region) (X : Type ℓ) : Type ℓ where
    constructor cochain16
    field
      lower16 : Cochain15 U X
      layer16 : (p : Cell) → rank p ≡ 15 → (u : Certificate U p) →
        Σ X (λ x → res15 (includeFaces u) {X = X} lower16 ≡ const15 (Below p) x)
  open Cochain16 public
  res16 : {U V : Region} → ((q : Cell) → U q → V q) →
    {X : Type ℓ} → Cochain16 V X → Cochain16 U X
  res16 j {X = X} s = cochain16 (res15 j {X = X} (lower16 s)) λ p r u → layer16 s p r (mapCertificate j u)
  const16 : (U : Region) {X : Type ℓ} → X → Cochain16 U X
  const16 U x = cochain16 (const15 U x) λ p r u → x , λ _ → const15 (Below p) x
  res-id16 : {X : Type ℓ} (U : Region) (s : Cochain16 U X) → res16 (λ q u → u) s ≡ s
  res-id16 U s = refl
  res-compose16 : {X : Type ℓ} {U V W : Region}
    (f : (q : Cell) → U q → V q) (g : (q : Cell) → V q → W q) (s : Cochain16 W X) →
    res16 f (res16 g s) ≡ res16 (λ q u → g q (f q u)) s
  res-compose16 f g s = refl
  res-constant16 : {X : Type ℓ} {U V : Region} (j : (q : Cell) → U q → V q) (x : X) →
    res16 j (const16 V x) ≡ const16 U x
  res-constant16 {U = U} j x _ = const16 U x
  record Cochain17 (U : Region) (X : Type ℓ) : Type ℓ where
    constructor cochain17
    field
      lower17 : Cochain16 U X
      layer17 : (p : Cell) → rank p ≡ 16 → (u : Certificate U p) →
        Σ X (λ x → res16 (includeFaces u) {X = X} lower17 ≡ const16 (Below p) x)
  open Cochain17 public
  res17 : {U V : Region} → ((q : Cell) → U q → V q) →
    {X : Type ℓ} → Cochain17 V X → Cochain17 U X
  res17 j {X = X} s = cochain17 (res16 j {X = X} (lower17 s)) λ p r u → layer17 s p r (mapCertificate j u)
  const17 : (U : Region) {X : Type ℓ} → X → Cochain17 U X
  const17 U x = cochain17 (const16 U x) λ p r u → x , λ _ → const16 (Below p) x
  res-id17 : {X : Type ℓ} (U : Region) (s : Cochain17 U X) → res17 (λ q u → u) s ≡ s
  res-id17 U s = refl
  res-compose17 : {X : Type ℓ} {U V W : Region}
    (f : (q : Cell) → U q → V q) (g : (q : Cell) → V q → W q) (s : Cochain17 W X) →
    res17 f (res17 g s) ≡ res17 (λ q u → g q (f q u)) s
  res-compose17 f g s = refl
  res-constant17 : {X : Type ℓ} {U V : Region} (j : (q : Cell) → U q → V q) (x : X) →
    res17 j (const17 V x) ≡ const17 U x
  res-constant17 {U = U} j x _ = const17 U x
