{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ProjectiveBlockExpansion where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Bool using (false; true)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma using (_×_)
import Cubical.Data.FinData as F
import Cubical.Data.Vec.Base as V
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun)
open import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis using (Mask)
open import HopfInvariantOne.Algebra.PrimitiveBinaryCobarTable using (weight)
import HopfInvariantOne.Algebra.CosimplicialDifferential as Sum
import HopfInvariantOne.Algebra.SquarefreeBlockRoutes as R
import HopfInvariantOne.Geometry.EMSquarefreeCoproduct as C
import HopfInvariantOne.Geometry.EMTaggedCupCoefficients as Tag
import HopfInvariantOne.Geometry.ProjectiveBlockProducts as B
import HopfInvariantOne.Geometry.ProjectiveBlockMonoid as Mono
import HopfInvariantOne.Serre.BorelEMMonomialValues as M
import HopfInvariantOne.SteenrodSource.CohomologyCartan as Cartan

module Product (X : Type₀) where
  module S = C.On X using (H; product; family)
  module A = M.At X using (module P; tag; raw; convert)
  tagged : ∀ {n} (ks : V.Vec ℕ n) → S.family ks → Mask n → A.P.Class
  tagged V.[] v tt = A.P.one
  tagged (k V.∷ ks) v (false , m) = tagged ks (v .snd) m
  tagged (k V.∷ ks) v (true , m) = A.raw (k , v .fst) (tagged ks (v .snd) m)
  native : ∀ {n} (ks : V.Vec ℕ n) (v : S.family ks) (m : Mask n) →
    A.tag (weight ks m) (S.product ks v m) ≡ tagged ks v m
  native V.[] v tt = refl
  native (k V.∷ ks) v (false , m) = native ks (v .snd) m
  native (k V.∷ ks) v (true , m) = cong (A.tag (k + q))
    (Cartan.Construction.cupH⁺-source X k q (v .fst) tail)
    ∙ sym (A.convert (k , v .fst) (q , tail))
    ∙ cong (A.raw (k , v .fst)) (native ks (v .snd) m)
    where
    q = weight ks m
    tail = S.product ks (v .snd) m

module At (Y : Type₀) (b : ℕ) where
  Z = B.Blocks Y b
  module Rte = R.With b using (Route; fold)
  module A = M.At Z using (raw; module P)
  module T = M.At Y using (raw; module P)
  module L = C.On Y using (family)
  module G = C.On Z using (family; Gr; H)
  module Bp = B.At Y using (external)
  module Bm = Mono.At Y using (source; neutral; one-slot; multiplicative)
  module P = Product Z using (tagged)
  component : (i : F.Fin b) (u : T.P.Class) → A.P.Class
  component i = Tag.Tag.pull Z (B.axis Y i)
  Split : ∀ {n} (ks : V.Vec ℕ n) → G.family ks → L.family ks → Type₀
  Split V.[] z v = Unit
  Split (k V.∷ ks) z v =
    (z .fst ≡ Sum.Summation.sumFin (G.Gr k) b (λ i → component i (k , v .fst) .snd))
    × Split ks (z .snd) (v .snd)
  local : ∀ {n} (ks : V.Vec ℕ n) → L.family ks → (m : Mask n) → Rte.Route m → F.Fin b → T.P.Class
  local V.[] v tt r i = T.P.one
  local (k V.∷ ks) v (false , m) = local ks (v .snd) m
  local (k V.∷ ks) v (true , m) (j , r) i =
    T.raw (Bm.source j (k , v .fst) i) (local ks (v .snd) m r i)
  module Reading (Vg : AbGroup ℓ-zero) where
    module H = Tag.Tag.Read Z Vg using (read; Coordinates; prefix; suffix)
    expansion : (ρ : H.Coordinates) {n : ℕ} (ks : V.Vec ℕ n)
      (z : G.family ks) (v : L.family ks) → Split ks z v → (m : Mask n) →
      H.read ρ (P.tagged ks z m) ≡ Rte.fold m Vg (λ r → H.read ρ (Bp.external b (local ks v m r)))
    expansion ρ V.[] z v split tt = cong (H.read ρ) (sym (Bm.neutral b))
    expansion ρ (k V.∷ ks) z v split (false , m) = expansion ρ ks (z .snd) (v .snd) (split .snd) m
    expansion ρ (k V.∷ ks) z v split (true , m) =
      cong (φ .fst) (split .fst) ∙ Sum.HomSummation.preserves-sum φ b (λ i → axis i .snd)
      ∙ Sum.Summation.sum-cong Vg b _ _ (λ i →
        expansion (H.prefix ρ (axis i)) ks (z .snd) (v .snd) (split .snd) m
        ∙ cong (Rte.fold m Vg) (funExt (regroup i)))
      where
      tail = P.tagged ks (z .snd) m
      φ = H.suffix ρ tail k
      u : T.P.Class
      u = k , v .fst
      axis : F.Fin b → A.P.Class
      axis i = component i (k , v .fst)
      regroup : ∀ i r → H.read ρ (A.raw (axis i) (Bp.external b (local ks (v .snd) m r)))
        ≡ H.read ρ (Bp.external b (local (k V.∷ ks) v (true , m) (i , r)))
      regroup i r = cong (H.read ρ) (cong (λ w → A.raw w (Bp.external b rest)) (sym (Bm.one-slot i u))
        ∙ sym (Bm.multiplicative b (Bm.source i u) rest))
        where rest = local ks (v .snd) m r
