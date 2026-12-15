{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MarkedProducts where

-- The two products of the BS³-induced Hopf map generate copies of ℤ/2.
-- The result applies at every stable sphere and every sufficient cutoff.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isMono)
open import Cubical.Algebra.Group.MorphismProperties
  using (GroupEquiv→GroupHom; GroupIso→GroupEquiv; makeIsGroupHom; compGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤGroup/2≅Bool)
open import Cubical.Algebra.Group.Instances.Bool using (BoolGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Range using (module Stem)
open import SphereSections using (from-base)
open import BS3OctonionicProjection using (projection; spherical)
import HopfProducts

open HopfProducts.Octonionic projection spherical public
  using (ση; σ²; ση-nonzero; σ²-nonzero; twice-ση; twice-σ²)

-- The proof of injectivity only uses the two distinct images of 0 and 1.
module Involution (G : Group₀) (x : fst G) (nz : ¬ (x ≡ GroupStr.1g (snd G)))
  (two : pos 2 ℤ[ G ]· x ≡ GroupStr.1g (snd G)) where
  private
    open GroupStr (snd G)
    read : Bool → fst G
    read true = 1g
    read false = x
    send : GroupHom BoolGroup G
    fst send = read
    snd send = makeIsGroupHom λ
      { false false → sym two ∙ cong (x ·_) (·IdR x)
      ; false true → sym (·IdR x)
      ; true b → sym (·IdL (read b)) }

    distinguish : isMono send
    distinguish {false} {false} p = refl
    distinguish {true} {true} p = refl
    distinguish {false} {true} p = Empty.rec (nz p)
    distinguish {true} {false} p = Empty.rec (nz (sym p))

    e = GroupIso→GroupEquiv ℤGroup/2≅Bool

  inclusion : GroupHom (ℤGroup/ 2) G
  inclusion = compGroupHom (GroupEquiv→GroupHom e) send

  injective : isMono inclusion
  injective {a} {b} p = sym (retEq (fst e) a) ∙ cong (invEq (fst e))
    (distinguish {fst (fst e) a} {fst (fst e) b} p) ∙ retEq (fst e) b

  image-of-one : fst inclusion (1 , tt) ≡ x
  image-of-one = refl

module Stable (s : ℕ) (x : fst (Stem.G s 0))
  (nz : ¬ (x ≡ GroupStr.1g (snd (Stem.G s 0))))
  (two : pos 2 ℤ[ Stem.G s 0 ]· x ≡ GroupStr.1g (snd (Stem.G s 0))) where
  module At {H : Group₀} (e : GroupEquiv (Stem.G s 0) H) where
    class : fst H
    class = fst (fst e) x

    abstract
      nonzero : ¬ (class ≡ GroupStr.1g (snd H))
      nonzero p = nz (sym (retEq (fst e) x)
        ∙ cong (invEq (fst e)) (p ∙ sym (IsGroupHom.pres1 (snd e)))
        ∙ retEq (fst e) (GroupStr.1g (snd (Stem.G s 0))))

      twice : pos 2 ℤ[ H ]· class ≡ GroupStr.1g (snd H)
      twice = sym (homPresℤ· (GroupEquiv→GroupHom e) x (pos 2))
        ∙ cong (fst (fst e)) two ∙ IsGroupHom.pres1 (snd e)

    open Involution H class nonzero twice public using (inclusion; injective; image-of-one)

  module Sphere (k : ℕ) = At (Stem.stabilize s k)
  module Spectrum (k : ℕ) = At (from-base s k)

-- Sphere k uses S^(s+2+k). Spectrum k uses the section through s+k.
module SigmaEta = Stable 8 ση ση-nonzero twice-ση
module SigmaSquare = Stable 14 σ² σ²-nonzero twice-σ²
