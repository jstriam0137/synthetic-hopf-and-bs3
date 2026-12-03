{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Principal.Cells.ValueBoundary7 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Data.Nat using (ℕ)
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Foundations.InductiveIdentityRight as Right
import Hopf.Foundations.InductiveIdentityComposition as Composition
import Hopf.Carriers.Canonical.Tower.Principal7 as Principal
import Hopf.Carriers.Principal.Cells.Packet7 as Data
open import Hopf.Carriers.Principal.Cells.Unit7 using (atRight; restore)

module Construction {ℓ : Level} (C : Type ℓ) (pr le : C → C → Type ℓ)
  (weak : {p q : C} → pr p q → le p q) (rank : C → ℕ) (ident : (p : C) → le p p)
  (T : C → C → Type ℓ) (propT : (p q : C) → isProp (T p q))
  (inside : (q p : C) → pr q p → (d : C) → T q d → T p d) (X : Type ℓ) where
  module B = Data.Construction C pr le weak rank ident T propT inside X using (module S; module P; module B; module Solid)
  module S = B.S
  module P = B.P
  module Solid (solid : (p : C) → isEquiv (S.const9 (T p) {X = X})) where
    module K = B.Solid solid using (module At; module Q)
    module Q = K.Q
    module PR = Principal.Construction.Solid C pr le weak rank ident T propT inside X solid using (module Run)
    module At (U V W : S.Region) (j : (p : C) → U p → V p)
      (d : P.TotalProgram7 V W) (inc : (p : C) → V p → W p)
      (fs : B.B.Selection V) (w : Q.Input V W d inc fs) where
      module A = K.At U V W j d inc fs w
      module Last = PR.Run U W A.d' A.inc' A.fs' A.w' using (module AtCone)
      module AtCell (p : C) (r : rank p ≡ 6) (u : S.Certificate U p) (i : I) (s : S.Cochain9 W X) where
        module J = A.Cell p r u
        module Z = Last.AtCone.At p u r i using (lowerV)
        site : S.Cochain6 U X → S.Cochain6 (S.Below p) X
        site = S.res6 {U = S.Below p} {V = U} (S.includeFaces u) {X = X}
        base : I → S.Cochain6 U X
        base a = Right.rightPath (A.lowerValue i s) a
        tag : I → J.L.Tag
        tag a = Right.rightPath (J.value i s) a
        bound : (a : I) → Id.Identity (fst (tag a)) (site (base a))
        bound a = Composition.compose (Id.apply fst (atRight (J.value i s) a))
          (Composition.compose (Z.lowerV s) (Id.reverse (Id.apply site (atRight (A.lowerValue i s) a))))
        cell : (a : I) → Σ X (λ y → site (base a) ≡ S.const6 (S.Below p) y)
        cell a = restore (S.const6 (S.Below p) {X = X}) (tag a) (bound a)
      valueLine : (i : I) (s : S.Cochain9 W X) →
        S.res7 {U = U} {V = V} j {X = X} (fst (A.before i) s) ≡ fst (A.after i) s
      valueLine i s a = S.cochain7 (Right.rightPath (A.lowerValue i s) a)
        (λ p r u → AtCell.cell p r u i s a)
