{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.LibraryCore where

-- Verification root for the reusable library layer.  Specific signed
-- octahedral geometry and the BS3 instance are outside this closure.
-- Clients import the individual modules for their explicit interfaces.
import SyntheticGeometry.ConnectedCover
import SyntheticGeometry.Descent
import SyntheticGeometry.SequentialContraction
import SyntheticGeometry.Cellular.Realization
import SyntheticGeometry.Cellular.Tower
import SyntheticGeometry.Cellular.Product
import SyntheticGeometry.Cellular.HomotopyDimension
import SyntheticGeometry.Cellular.DimensionFibrations
import SyntheticGeometry.Cellular.MayerVietorisNull
import SyntheticGeometry.Cellular.CohomologyContraction
