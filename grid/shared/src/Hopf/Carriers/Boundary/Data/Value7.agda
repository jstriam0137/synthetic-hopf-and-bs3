{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Boundary.Data.Value7 where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
import Hopf.Cochains.BoundedCochains as Cochains
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Foundations.InductiveIdentityComposition as IC
import Hopf.Foundations.InductiveIdentityRight as Right
import Hopf.Carriers.Boundary.Evaluation.CornerData as CornerData
import Hopf.Carriers.Boundary.Data.Structural7 as Data
import Hopf.Carriers.Canonical.Tower.PrincipalValue6 as Previous

module Construction {ℓ : Level} (Cell : Type ℓ)
  (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (rank : Cell → ℕ) (ident : (p : Cell) → inclusive p p)
  (T : Cell → Cell → Type ℓ)
  (propT : (p q : Cell) → isProp (T p q))
  (inside : (q p : Cell) → proper q p → (d : Cell) → T q d → T p d)
  (X : Type ℓ) where

  module D = Data.Construction Cell proper inclusive weaken rank ident T propT inside X using (module S; module P; Selection; lowerPair; module Solid)
  open D public using (module S; module P; Selection; lowerPair)
  module Solid (solid : (p : Cell) → isEquiv (S.const9 (T p) {X = X})) where
    module Z = D.Solid solid using (module Q; module At)
    module Q = Z.Q
    module N = Previous.Construction.Solid Cell proper inclusive weaken rank ident T propT inside X solid using (mapValue)
    module CC = Cochains.Construction Cell proper inclusive weaken rank using (lower7)
    module Run (U V W : S.Region) (j : (q : Cell) → V q → W q)
      (d : P.TotalProgram7 U V) (inc : (q : Cell) → U q → V q) (fs : Selection U) (w : Q.Input U V d inc fs) where
      before = Q.readback U V d inc fs w
      after = Q.readback U W (P.mapTotal7 {U = U} {V = V} {W = W} j d)
        (λ q v → j q (inc q v)) fs (Q.mapInput {U = U} {V = V} {W = W} j d inc fs w)
      lower : (i : I) (s : S.Cochain9 W X) → Id.Identity {A = S.Cochain6 U X}
        (CC.lower7 (fst (before i) (S.res9 j {X = X} s))) (CC.lower7 (fst (after i) s))
      lower i s = N.mapValue {U = U} {V = V} {W = W} j (lowerPair d) inc fs (Q.lowerInput w) i s
      line : (i : I) (s : S.Cochain9 W X) → fst (before i) (S.res9 j {X = X} s) ≡ fst (after i) s
      line i s a = S.cochain7 (Right.rightPath (lower i s) a)
        (λ p r u → snd (Right.rightPath (Z.At.cell U V W j d inc fs w p r u i s) a))
      right : (i : I) (s : S.Cochain9 W X) (a : I) → Id.Identity {A = S.Cochain7 U X} (line i s a) (fst (after i) s)
      right i s a = Id.identity {x = fst (after i) s}
    mapValue : {U V W : S.Region} (j : (p : Cell) → V p → W p)
      (d : P.TotalProgram7 U V) (inc : (p : Cell) → U p → V p) (fs : Selection U)
      (w : Q.Input U V d inc fs) (i : I) (s : S.Cochain9 W X) →
      Id.Identity {A = S.Cochain7 U X}
        (fst (Q.readback U V d inc fs w i) (S.res9 j {X = X} s))
        (fst (Q.readback U W (P.mapTotal7 {U = U} {V = V} {W = W} j d)
          (λ q v → j q (inc q v)) fs (Q.mapInput {U = U} {V = V} {W = W} j d inc fs w) i) s)
    mapValue {U = U} {V = V} {W = W} j d inc fs w i s = Run.right U V W j d inc fs w i s i0
